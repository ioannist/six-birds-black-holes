import SixBirdsBH.Replica.PhysicalReplicaPolynomial
import SixBirdsBH.Replica.PhysicalReplicaCollisions

/-! The disjoint-support part of the actual replica trace agrees exactly
with complete-colour Gaussian pairing, before any analytic limit. -/
noncomputable section
open Matrix Finset
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

def physicalPlacementColour {n m r : ℕ} (p : PhysicalSYKPlacement n m r) :
    PhysicalGaussianColours r :=
  match p with
  | (a,_,.inl _) => .inl a
  | (_,b,.inr (.inl _)) => .inr (.inl b)
  | (a,b,.inr (.inr _)) => .inr (.inr (a,b))

private theorem mem_observed_support {n m r : ℕ} (p : PhysicalSYKPlacement n m r) (i : Fin r)
    {a : MajoranaLabel n} (ha : a ∈ physicalSYKObservedLetters i p) :
    a ∈ physicalSYKObservedSupport p.2.2 := by
  rcases p with ⟨u,v,s | s | ⟨s,t⟩⟩ <;>
    by_cases h : i=u <;>
      simp_all [physicalSYKObservedLetters, physicalSYKObservedSupport, majoranaSupportWord]

private theorem mem_complementary_support {n m r : ℕ} (p : PhysicalSYKPlacement n m r) (i : Fin r)
    {a : MajoranaLabel m} (ha : a ∈ physicalSYKComplementaryLetters i p) :
    a ∈ physicalSYKComplementarySupport p.2.2 := by
  rcases p with ⟨u,v,s | s | ⟨s,t⟩⟩ <;>
    by_cases h : i=v <;>
      simp_all [physicalSYKComplementaryLetters, physicalSYKComplementarySupport, majoranaSupportWord]

private theorem matching_colour_same_operator {n m r : ℕ} (a b : PhysicalSYKPlacement n m r)
    (hw : a.2.2 = b.2.2) (hc : physicalPlacementColour a = physicalPlacementColour b) :
    physicalSYKPlacedOperator a = physicalSYKPlacedOperator b := by
  rcases a with ⟨u,v,w⟩
  rcases b with ⟨s,t,x⟩
  change w = x at hw
  subst x
  rcases w with w | w | ⟨w,z⟩
  · simp [physicalPlacementColour] at hc
    subst s
    exact physical_colour_left_independent_of_complement_slot u v t _
  · simp [physicalPlacementColour] at hc
    subst t
    exact physical_colour_right_independent_of_observed_slot u s v _
  · simp [physicalPlacementColour] at hc
    rcases hc with ⟨rfl,rfl⟩
    rfl

private theorem mismatch_has_single_letter {n m r : ℕ} (a b : PhysicalSYKPlacement n m r)
    (hw : a.2.2 = b.2.2) (hc : physicalPlacementColour a ≠ physicalPlacementColour b) :
    (∃ i x, ((physicalSYKObservedLetters i a) ++ (physicalSYKObservedLetters i b)).count x = 1) ∨
      (∃ i x, ((physicalSYKComplementaryLetters i a) ++ (physicalSYKComplementaryLetters i b)).count x = 1) := by
  have single {q d : ℕ} (s : MajoranaSupport q d) (hd : 0 < d) :
      ∃ x, (majoranaSupportWord s).count x = 1 := by
    have hn : (majoranaSupportWord s).length ≠ 0 := by rw [majorana_support_word_length]; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hn))
    exact ⟨x,List.count_eq_one_of_mem (majorana_support_word_nodup s) hx⟩
  rcases a with ⟨u,v,w⟩
  rcases b with ⟨s,t,x⟩
  change w = x at hw
  subst x
  rcases w with w | w | ⟨w,z⟩
  · have hs : u ≠ s := by simpa [physicalPlacementColour] using hc
    obtain ⟨x,hx⟩ := single w (by decide)
    exact Or.inl ⟨u,x,by simpa [physicalSYKObservedLetters,hs] using hx⟩
  · have ht : v ≠ t := by simpa [physicalPlacementColour] using hc
    obtain ⟨x,hx⟩ := single w (by decide)
    exact Or.inr ⟨v,x,by simpa [physicalSYKComplementaryLetters,ht] using hx⟩
  · by_cases hs : u=s
    · have ht : v ≠ t := by simpa [physicalPlacementColour,hs] using hc
      obtain ⟨x,hx⟩ := single z (by decide)
      exact Or.inr ⟨v,x,by simpa [physicalSYKComplementaryLetters,ht] using hx⟩
    · obtain ⟨x,hx⟩ := single w (by decide)
      exact Or.inl ⟨u,x,by simpa [physicalSYKObservedLetters,hs] using hx⟩

private theorem count_one_on_unique_pair {D X : Type*} [BEq X] [LawfulBEq X] {k : ℕ}
    (F : D → List X) (p : Fin k → D × D) (l : List D)
    (h : l.Perm ((List.ofFn p).flatMap (fun q => [q.1,q.2]))) (i : Fin k) (x : X)
    (hi : (F (p i).1 ++ F (p i).2).count x = 1)
    (hj : ∀ j, j ≠ i → x ∉ (F (p j).1 ++ F (p j).2)) :
    (l.flatMap F).count x = 1 := by
  rw [(h.flatMap_right F).count_eq x, List.flatMap_assoc, List.count_flatMap,
    List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single i]
  · simpa using hi
  · intro j _ hji
    exact List.count_eq_zero_of_not_mem (by simpa using hj j hji)
  · simp

/-- Every disjoint-support allocation with a mismatched active endpoint
has zero trace on the actual physical basis. -/
theorem physical_syk_disjoint_mismatch_trace {n m r k : ℕ}
    (p : Fin k → PhysicalSYKPlacement n m r × PhysicalSYKPlacement n m r)
    (l : List (PhysicalSYKPlacement n m r))
    (hl : l.Perm ((List.ofFn p).flatMap (fun q => [q.1,q.2])))
    (hw : ∀ i, (p i).1.2.2 = (p i).2.2.2)
    (hd : ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (p i).1.2.2 (p j).1.2.2)
    (i : Fin k) (hc : physicalPlacementColour (p i).1 ≠ physicalPlacementColour (p i).2) :
    (physicalColourWord (l.map physicalSYKPlacementFactor)).trace = 0 := by
  rcases mismatch_has_single_letter (p i).1 (p i).2 (hw i) hc with ⟨a,x,hx⟩ | ⟨b,x,hx⟩
  · apply physical_syk_coloured_trace_zero l a
    refine Or.inl ⟨x,?_⟩
    have hmem : x ∈ physicalSYKObservedSupport (p i).1.2.2 := by
      have h := List.count_pos_iff.mp (by omega : 0 <
        (physicalSYKObservedLetters a (p i).1 ++ physicalSYKObservedLetters a (p i).2).count x)
      rcases List.mem_append.mp h with h | h
      · exact mem_observed_support _ _ h
      · rw [hw i]
        exact mem_observed_support _ _ h
    have hcount := count_one_on_unique_pair (physicalSYKObservedLetters a) p l hl i x hx (by
      intro j hji hj
      have hnot := Finset.disjoint_left.mp (hd i j hji.symm).1 hmem
      rcases List.mem_append.mp hj with hj | hj
      · exact hnot (mem_observed_support _ _ hj)
      · rw [hw j] at hnot
        exact hnot (mem_observed_support _ _ hj))
    rw [hcount]
    decide
  · apply physical_syk_coloured_trace_zero l b
    refine Or.inr ⟨x,?_⟩
    have hmem : x ∈ physicalSYKComplementarySupport (p i).1.2.2 := by
      have h := List.count_pos_iff.mp (by omega : 0 <
        (physicalSYKComplementaryLetters b (p i).1 ++ physicalSYKComplementaryLetters b (p i).2).count x)
      rcases List.mem_append.mp h with h | h
      · exact mem_complementary_support _ _ h
      · rw [hw i]
        exact mem_complementary_support _ _ h
    have hcount := count_one_on_unique_pair (physicalSYKComplementaryLetters b) p l hl i x hx (by
      intro j hji hj
      have hnot := Finset.disjoint_left.mp (hd i j hji.symm).2 hmem
      rcases List.mem_append.mp hj with hj | hj
      · exact hnot (mem_complementary_support _ _ hj)
      · rw [hw j] at hnot
        exact hnot (mem_complementary_support _ _ hj))
    rw [hcount]
    decide

theorem physical_syk_disjoint_matched_trace {n m r k : ℕ}
    (p : Fin k → PhysicalSYKPlacement n m r × PhysicalSYKPlacement n m r)
    (l : List (PhysicalSYKPlacement n m r))
    (hl : l.Perm ((List.ofFn p).flatMap (fun q => [q.1,q.2])))
    (hw : ∀ i, (p i).1.2.2 = (p i).2.2.2)
    (hd : ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (p i).1.2.2 (p j).1.2.2)
    (hc : ∀ i, physicalPlacementColour (p i).1 = physicalPlacementColour (p i).2) :
    (physicalColourWord (l.map physicalSYKPlacementFactor)).trace =
      Fintype.card (Fin r → PhysicalSYKBasis n m) := by
  let op := @physicalSYKPlacedOperator n m r
  have hop (i : Fin k) : op (p i).2 = op (p i).1 :=
    (matching_colour_same_operator _ _ (hw i) (hc i)).symm
  have hp := hl.map op
  rw [List.map_flatMap] at hp
  have hm : ∀ M ∈ l.map op, ∃ i, M = op (p i).1 := by
    intro M hM
    obtain ⟨q,hq,hMq⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hM)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hop] at hMq
    exact ⟨i,hMq.elim id id⟩
  have hcomm : (l.map op).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro M hM N hN
    obtain ⟨i,rfl⟩ := hm M hM
    obtain ⟨j,rfl⟩ := hm N hN
    by_cases h : i=j
    · subst j
      exact Commute.refl _
    · apply physical_syk_placed_disjoint_commute
      · intro a x hx hy
        exact Finset.disjoint_left.mp (hd i j h).1 (mem_observed_support _ _ hx) (mem_observed_support _ _ hy)
      · intro b x hx hy
        exact Finset.disjoint_left.mp (hd i j h).2 (mem_complementary_support _ _ hx) (mem_complementary_support _ _ hy)
  have hl' : (l.map op).Perm ((List.ofFn fun i => (p i).1).flatMap fun q => [op q,op q]) := by
    apply hp.trans
    apply List.Perm.of_eq
    rw [show (List.ofFn fun i => (p i).1) = (List.ofFn p).map Prod.fst by simp [List.map_ofFn,Function.comp_def],
      List.flatMap_map]
    apply List.flatMap_congr
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    simp [hop]
  have hone (L : List (PhysicalSYKPlacement n m r)) :
      ((L.flatMap (fun q => [op q,op q])).prod) = 1 := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.flatMap_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]
      exact physical_syk_placed_square q
  unfold physicalColourWord
  rw [List.map_map]
  change ((l.map op).prod).trace = _
  rw [hl'.prod_eq' hcomm, hone, Matrix.trace_one]

#print axioms physical_syk_disjoint_mismatch_trace
#print axioms physical_syk_disjoint_matched_trace

private theorem physical_colour_placement_spec {n m r : ℕ} (c : PhysicalGaussianColours r)
    (w : physicalSYKLabels n m) (q : PhysicalSYKPlacement n m r)
    (h : physicalSYKColourPlacement c w = some q) : q.2.2 = w ∧ physicalPlacementColour q = c := by
  rcases c with a | b | ⟨a,b⟩ <;> rcases w with s | t | ⟨s,t⟩ <;>
    simp [physicalSYKColourPlacement] at h <;> subst q <;> exact ⟨rfl,rfl⟩

private def disjointComparatorTrace {n m r k : ℕ} (colours : Fin k → PhysicalGaussianColours r)
    (p : List (Fin k × Fin k)) (hp : p ∈ replicaPairings (List.finRange k))
    (a : Fin p.length → physicalSYKLabels n m) : ℂ := by
  classical
  exact if (∀ j, (physicalSYKColourPlacement (colours j)
      (a ((replicaPairingEndpoints p hp).symm j).1)).isSome) ∧
      (∀ i : Fin p.length, colours (p.get i).1 = colours (p.get i).2) then
    (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) else 0

set_option maxHeartbeats 1000000 in
/-- In the actual positional Wick expansion the whole ordered trace
agrees with the complete-colour indicator on every disjoint allocation.
An incompatible source kind gives a zero factor. -/
theorem physical_syk_wick_disjoint_agreement {n m r k : ℕ}
    (colours : Fin k → PhysicalGaussianColours r) (p : List (Fin k × Fin k))
    (hp : p ∈ replicaPairings (List.finRange k)) (a : Fin p.length → physicalSYKLabels n m)
    (hd : ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (a i) (a j)) :
    (orderedFactors (fun j => physicalSYKColourMonomial (colours j)
      (a ((replicaPairingEndpoints p hp).symm j).1))).trace =
        disjointComparatorTrace colours p hp a := by
  classical
  let e := replicaPairingEndpoints p hp
  let w (j : Fin k) := a (e.symm j).1
  let Q (j : Fin k) := physicalSYKColourPlacement (colours j) (w j)
  let M (j : Fin k) := physicalSYKColourMonomial (colours j) (w j)
  unfold disjointComparatorTrace
  change (orderedFactors M).trace = if (∀ j : Fin k, (Q j).isSome) ∧
      (∀ i : Fin p.length, colours (p.get i).1 = colours (p.get i).2) then
    (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) else 0
  by_cases hv : ∀ j, (Q j).isSome
  · have hq (j) : ∃ q, Q j = some q := Option.isSome_iff_exists.mp (hv j)
    choose q hq using hq
    have hs (j) := physical_colour_placement_spec (colours j) (w j) (q j) (hq j)
    have hM (j) : M j = physicalSYKPlacedOperator (q j) := by
      change (Q j).elim _ _ = _
      rw [hq]
      rfl
    let pairs (i : Fin p.length) := (q (p.get i).1,q (p.get i).2)
    have hleft (i : Fin p.length) : w (p.get i).1 = a i := by
      change w (e (i,false)) = a i
      simp [w]
    have hright (i : Fin p.length) : w (p.get i).2 = a i := by
      change w (e (i,true)) = a i
      simp [w]
    have he (i : Fin p.length) : (pairs i).1.2.2 = (pairs i).2.2.2 := by
      change (q (p.get i).1).2.2 = (q (p.get i).2).2.2
      rw [(hs _).1, (hs _).1, hleft, hright]
    have hd' (i j : Fin p.length) (hij : i ≠ j) :
        physicalSYKSupportsDisjoint (pairs i).1.2.2 (pairs j).1.2.2 := by
      simpa only [pairs, (hs _).1, hleft] using hd i j hij
    have hperm := (replica_pairing_perm _ _ hp).symm.map q
    rw [← List.ofFn_eq_map, List.map_flatMap] at hperm
    have hpairs : (List.ofFn q).Perm ((List.ofFn pairs).flatMap (fun x => [x.1,x.2])) := by
      have hmap : List.ofFn pairs = p.map (Prod.map q q) :=
        List.ofFn_getElem_eq_map p (Prod.map q q)
      rw [hmap, List.flatMap_map]
      simpa only [List.map_cons, List.map_nil, Function.comp_apply, Prod.map_fst, Prod.map_snd] using hperm
    have htrace : (orderedFactors M).trace = (physicalColourWord ((List.ofFn q).map physicalSYKPlacementFactor)).trace := by
      unfold orderedFactors physicalColourWord
      rw [List.map_map, List.map_ofFn]
      congr 2
      apply congrArg List.ofFn
      funext j
      exact hM j
    rw [htrace]
    by_cases hc : ∀ i : Fin p.length, colours (p.get i).1 = colours (p.get i).2
    · rw [if_pos ⟨hv,hc⟩]
      apply physical_syk_disjoint_matched_trace pairs _ hpairs he hd'
      intro i
      simpa only [pairs, (hs _).2] using hc i
    · rw [if_neg (fun h => hc h.2)]
      push_neg at hc
      obtain ⟨i,hi⟩ := hc
      apply physical_syk_disjoint_mismatch_trace pairs _ hpairs he hd' i
      simpa only [pairs, (hs _).2] using hi
  · rw [if_neg (fun h => hv h.1)]
    push_neg at hv
    obtain ⟨j,hj⟩ := hv
    have h0 : M j = 0 := by
      have h : Q j = none := by
        cases he : Q j with
        | none => rfl
        | some q => exact (hj (by simp [he])).elim
      change (Q j).elim _ _ = _
      rw [h]
      rfl
    unfold orderedFactors
    rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨j,h0⟩), Matrix.trace_zero]

#print axioms physical_syk_wick_disjoint_agreement

private theorem product_zero_or_isometric {I : Type*} [Fintype I] [DecidableEq I]
    (L : List (Matrix I I ℂ)) (h : ∀ M ∈ L, M = 0 ∨ Mᴴ * M = 1) :
    L.prod = 0 ∨ L.prodᴴ * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons M L ih =>
    rcases h M (by simp) with hM | hM
    · exact Or.inl (by simp [hM])
    · rcases ih (fun N hN => h N (List.mem_cons_of_mem _ hN)) with hL | hL
      · exact Or.inl (by simp [hL])
      · exact Or.inr (by
          rw [List.prod_cons, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc L.prodᴴ, hM, mul_one, hL])

private theorem physical_trace_norm_le_card {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (h : Mᴴ * M = 1) : ‖M.trace‖ ≤ Fintype.card I := by
  have hentry (i : I) : ‖M i i‖ ≤ 1 := by
    have hs := congrArg (fun N : Matrix I I ℂ => (N i i).re) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re] at hs
    rw [Complex.re_sum] at hs
    have hreal (j : I) : (star (M j i) * M j i).re = ‖M j i‖^2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    simp_rw [hreal] at hs
    have hh := Finset.single_le_sum (f := fun j => ‖M j i‖^2)
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => sq_nonneg _) (Finset.mem_univ i)
    rw [hs] at hh
    nlinarith [norm_nonneg (M i i)]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i _ => hentry i))

theorem physical_syk_placement_trace_norm_bound {n m r k : ℕ}
    (colours : Fin k → PhysicalReplicaWordPlacement r) (w : Fin k → physicalSYKLabels n m) :
    ‖(orderedFactors (fun j => physicalSYKWordMonomial (colours j) (w j))).trace‖ ≤
      Fintype.card (Fin r → PhysicalSYKBasis n m) := by
  unfold orderedFactors
  rcases product_zero_or_isometric (List.ofFn
      (fun j => physicalSYKWordMonomial (colours j) (w j))) (fun M hM => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM
    exact physical_word_monomial_zero_or_isometric (colours j) (w j)) with h | h
  · rw [h, Matrix.trace_zero, norm_zero]
    positivity
  · exact physical_trace_norm_le_card _ h

theorem physical_syk_coloured_trace_norm_bound {n m r k : ℕ}
    (colours : Fin k → PhysicalGaussianColours r) (w : Fin k → physicalSYKLabels n m) :
    ‖(orderedFactors (fun j => physicalSYKColourMonomial (colours j) (w j))).trace‖ ≤
      Fintype.card (Fin r → PhysicalSYKBasis n m) :=
  physical_syk_placement_trace_norm_bound (Sum.inl ∘ colours) w

#print axioms physical_syk_coloured_trace_norm_bound

def physicalSYKGaussianWickTrace {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalGaussianColours r) : ℂ :=
  ((replicaPairings (List.finRange k)).attach.map (fun p =>
    ∑ a : Fin p.val.length → physicalSYKLabels n m,
      (∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)) *
        disjointComparatorTrace colours p.val p.property a)).sum

theorem list_norm_sum_map_sub_le {X : Type*} (L : List X) (F G : X → ℂ) (B : ℝ)
    (h : ∀ x ∈ L, ‖F x - G x‖ ≤ B) :
    ‖(L.map F).sum - (L.map G).sum‖ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (by
      linarith [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))])

set_option maxHeartbeats 1000000 in
/-- The finite physical mean error, before the exponential series, is
the total bad support weight, multiplied by at most twice the carrier
dimension. The formula uses the same Gaussian draw as the actual cycle. -/
theorem physical_syk_wick_mean_collision_error {n m r d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat : ℝ) (colours : Fin (2*d) → PhysicalGaussianColours r) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    ‖(∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m) -
        physicalSYKGaussianWickTrace (n := n) (m := m) J Jhat colours‖ ≤
      ((2*d-1).doubleFactorial : ℝ) * ((2 * Fintype.card (Fin r → PhysicalSYKBasis n m) : ℕ) : ℝ) *
        (d : ℝ)^2 * (32 / ((2 * min n m : ℕ) : ℝ)) * V^d := by
  classical
  let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let price := 32 / ((2 * min n m : ℕ) : ℝ)
  rw [physical_syk_coloured_wick_expansion, physicalSYKGaussianWickTrace]
  have hpairs := replica_pairing_count d (List.finRange (2*d)) (by simp)
  have hterm (p : List (Fin (2*d) × Fin (2*d))) (hp : p ∈ replicaPairings (List.finRange (2*d))) :
      let e := replicaPairingEndpoints p hp
      let F (a : Fin p.length → physicalSYKLabels n m) :=
        (orderedFactors (fun j => physicalSYKColourMonomial (colours j) (a (e.symm j).1))).trace
      let z (a : Fin p.length → physicalSYKLabels n m) :=
        ∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)
      ‖(∑ a, z a * F a) - ∑ a, z a * disjointComparatorTrace colours p hp a‖ ≤
        2*D*(d : ℝ)^2*price*V^d := by
    dsimp only
    let e := replicaPairingEndpoints p hp
    let F (a : Fin p.length → physicalSYKLabels n m) :=
      (orderedFactors (fun j => physicalSYKColourMonomial (colours j) (a (e.symm j).1))).trace
    let G := disjointComparatorTrace (n := n) (m := m) colours p hp
    have hG (a : Fin p.length → physicalSYKLabels n m) : ‖G a‖ ≤ D := by
      unfold G disjointComparatorTrace
      split
      · exact le_of_eq (Complex.norm_natCast _)
      · rw [norm_zero]
        dsimp [D]
        positivity
    have h := physical_syk_weighted_allocation_comparison hn hm J Jhat D (by dsimp [D]; positivity) F G
      (fun a => physical_syk_coloured_trace_norm_bound _ _) hG
      (fun a ha => physical_syk_wick_disjoint_agreement colours p hp a ha)
    exact h.trans_eq (by rw [replica_pairing_size p hp rfl])
  refine (list_norm_sum_map_sub_le _ _ _ _ (fun p _ => hterm p.val p.property)).trans_eq ?_
  rw [List.length_attach, hpairs]
  dsimp only [D,price,V]
  push_cast
  ring

#print axioms physical_syk_wick_mean_collision_error

/-- The commuting comparator has independent variables on the complete
colours. Each variance is the sum of the compatible original source
variances, including all terms in that bank. -/
def physicalSYKColourVariance (n m : ℕ) {r : ℕ} (J Jhat : ℝ)
    (c : PhysicalGaussianColours r) : ℝ≥0 :=
  ∑ w : physicalSYKLabels n m,
    if (physicalSYKColourPlacement c w).isSome then physicalSYKNonnegativeVariance J Jhat w else 0

set_option maxHeartbeats 1000000 in
theorem physical_syk_gaussian_wick_trace_eq {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalGaussianColours r) :
    physicalSYKGaussianWickTrace (n := n) (m := m) J Jhat colours =
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) *
        (gaussianWordMoment (physicalSYKColourVariance n m J Jhat) (List.ofFn colours) : ℂ) := by
  classical
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)
  let ν := physicalSYKColourVariance n m (r := r) J Jhat
  let v (w : physicalSYKLabels n m) := (physicalSYKNonnegativeVariance J Jhat w : ℂ)
  let B (p : List (Fin k × Fin k)) := gaussianPairWeight ν (p.map (Prod.map colours colours))
  have hl (l : List ℝ) : (l.sum : ℂ) = (l.map Complex.ofReal).sum := map_list_sum Complex.ofRealHom l
  rw [physicalSYKGaussianWickTrace, gaussian_word_positional_pairings, hl, List.map_map,
    ← List.sum_map_mul_left]
  change _ = ((replicaPairings (List.finRange k)).map (fun b => D * (B b : ℂ))).sum
  rw [← List.attach_map_val (l := replicaPairings (List.finRange k)) (f := fun b => D * (B b : ℂ))]
  congr 1
  apply List.map_congr_left
  intro p _
  let e := replicaPairingEndpoints p.val p.property
  let S (i : Fin p.val.length) (w : physicalSYKLabels n m) :=
    (physicalSYKColourPlacement (colours (p.val.get i).1) w).isSome ∧
      colours (p.val.get i).1 = colours (p.val.get i).2
  let g (i : Fin p.val.length) (w : physicalSYKLabels n m) : ℂ := if S i w then v w else 0
  have hleft (a : Fin p.val.length → physicalSYKLabels n m) (i : Fin p.val.length) :
      a (e.symm (p.val.get i).1).1 = a i := by
    change a (e.symm (e (i,false))).1 = _
    rw [e.symm_apply_apply]
  have hright (a : Fin p.val.length → physicalSYKLabels n m) (i : Fin p.val.length) :
      a (e.symm (p.val.get i).2).1 = a i := by
    change a (e.symm (e (i,true))).1 = _
    rw [e.symm_apply_apply]
  have hs (a : Fin p.val.length → physicalSYKLabels n m) :
      ((∀ j, (physicalSYKColourPlacement (colours j) (a (e.symm j).1)).isSome) ∧
        (∀ i : Fin p.val.length, colours (p.val.get i).1 = colours (p.val.get i).2)) ↔
      ∀ i, S i (a i) := by
    constructor
    · rintro ⟨hl,hr⟩ i
      refine ⟨?_,hr i⟩
      simpa only [hleft] using hl (p.val.get i).1
    · intro h
      refine ⟨?_,fun i => (h i).2⟩
      intro j
      obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective j
      rw [e.symm_apply_apply]
      cases b
      · exact (h i).1
      · change (physicalSYKColourPlacement (colours (p.val.get i).2) (a i)).isSome
        rw [← (h i).2]
        exact (h i).1
  have hpair (a : Fin p.val.length → physicalSYKLabels n m) :
      (∏ i, v (a i)) * disjointComparatorTrace colours p.val p.property a =
        D * ∏ i, g i (a i) := by
    unfold disjointComparatorTrace
    by_cases h : ∀ i, S i (a i)
    · rw [if_pos ((hs a).mpr h), mul_comm]
      simp only [g, if_pos (h _), D]
    · rw [if_neg (fun ha => h ((hs a).mp ha)), mul_zero]
      push_neg at h
      obtain ⟨i,hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (a i) = 0 by exact if_neg hi), mul_zero]
  have hg (i : Fin p.val.length) :
      ∑ w, g i w = if colours (p.val.get i).1 = colours (p.val.get i).2 then
        (ν (colours (p.val.get i).1) : ℂ) else 0 := by
    by_cases h : colours (p.val.get i).1 = colours (p.val.get i).2
    · rw [if_pos h]
      unfold ν physicalSYKColourVariance
      push_cast
      apply Finset.sum_congr rfl
      intro w _
      simp only [g,S,v,h,and_true]
      split <;> simp_all only [if_true, if_false, NNReal.coe_zero, Complex.ofReal_zero]
    · simp only [g,S,h,and_false,if_false,Finset.sum_const_zero]
  have hB : (B p.val : ℂ) =
      ∏ i : Fin p.val.length, if colours (p.val.get i).1 = colours (p.val.get i).2 then
        (ν (colours (p.val.get i).1) : ℂ) else 0 := by
    unfold B gaussianPairWeight
    rw [List.map_map, ← List.ofFn_getElem_eq_map, List.prod_ofFn, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Complex.ofReal (if colours (p.val.get i).1 = colours (p.val.get i).2 then
      (ν (colours (p.val.get i).1) : ℝ) else 0) = _
    split <;> simp_all
  change (∑ a, (∏ i, v (a i)) * disjointComparatorTrace colours p.val p.property a) = D * (B p.val : ℂ)
  simp_rw [hpair]
  rw [← Finset.mul_sum, ← Fintype.prod_sum, hB]
  simp [hg]

#print axioms physical_syk_gaussian_wick_trace_eq

theorem physical_syk_normalized_word_mean_error {n m r d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat : ℝ) (colours : Fin (2*d) → PhysicalGaussianColours r) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    ‖(∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m) /
          (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) -
        (gaussianWordMoment (physicalSYKColourVariance n m J Jhat) (List.ofFn colours) : ℂ)‖ ≤
      ((2*d-1).doubleFactorial : ℝ) * (d : ℝ)^2 * (64 / ((2 * min n m : ℕ) : ℝ)) * V^d := by
  let D := Fintype.card (Fin r → PhysicalSYKBasis n m)
  let M := ∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m
  let G := (gaussianWordMoment (physicalSYKColourVariance n m J Jhat) (List.ofFn colours) : ℂ)
  let v := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  have hD : 0 < D := Fintype.card_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h := physical_syk_wick_mean_collision_error hn hm J Jhat colours
  rw [physical_syk_gaussian_wick_trace_eq] at h
  change ‖M - (D : ℂ) * G‖ ≤ _ at h
  change ‖M / (D : ℂ) - G‖ ≤ _
  rw [show M / (D : ℂ) - G = (M - (D : ℂ) * G) / (D : ℂ) by field_simp,
    norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hD').mpr
  refine h.trans_eq ?_
  push_cast
  ring

theorem physical_syk_odd_word_mean_zero {n m r d : ℕ} (J Jhat : ℝ)
    (colours : Fin (2*d+1) → PhysicalGaussianColours r) :
    (∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m) = 0 := by
  have hpair : replicaPairings (List.finRange (2*d+1)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have h := Fintype.card_congr (replicaPairingEndpoints p hp)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  have hatt : (replicaPairings (List.finRange (2*d+1))).attach = [] :=
    List.length_eq_zero_iff.mp (by rw [List.length_attach, hpair]; rfl)
  rw [physical_syk_coloured_wick_expansion, hatt]
  rfl

#print axioms physical_syk_normalized_word_mean_error
#print axioms physical_syk_odd_word_mean_zero

set_option maxHeartbeats 1000000 in
/-- The mean trace of any even ordered coloured word has the same
double-factorial bound as the scalar Gaussian with the full source
variance. This also applies to the doubled word in the Frobenius norm. -/
theorem physical_syk_placement_even_word_mean_bound {n m r d : ℕ} (J Jhat : ℝ)
    (colours : Fin (2*d) → PhysicalReplicaWordPlacement r) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    ‖∫ g, (orderedFactors (fun j => physicalSYKWordField J Jhat g (colours j))).trace ∂physicalSYKDraw n m‖ ≤
      ((2*d-1).doubleFactorial : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * V^d := by
  classical
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let v := physicalSYKVariance (n := n) (m := m) J Jhat
  let V := ∑ b, v b
  unfold physicalSYKWordField
  rw [physical_syk_gaussian_matrix_wick]
  have h (p : List (Fin (2*d) × Fin (2*d))) (hp : p ∈ replicaPairings (List.finRange (2*d))) :
      ‖∑ a : Fin p.length → physicalSYKLabels n m,
        (∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)) *
          (orderedFactors (fun j => physicalSYKWordMonomial (colours j)
            (a ((replicaPairingEndpoints p hp).symm j).1))).trace‖ ≤ D * V^d := by
    let z (a : Fin p.length → physicalSYKLabels n m) := ∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)
    let F (a : Fin p.length → physicalSYKLabels n m) :=
      (orderedFactors (fun j => physicalSYKWordMonomial (colours j)
        (a ((replicaPairingEndpoints p hp).symm j).1))).trace
    have hnz (a) : ‖z a‖ = ∏ i, v (a i) := by
      unfold z
      rw [Complex.norm_prod]
      apply Finset.prod_congr rfl
      intro i _
      change ‖((v (a i) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (physicalSYKNonnegativeVariance J Jhat (a i)).coe_nonneg
    change ‖∑ a, z a * F a‖ ≤ _
    calc
      _ ≤ ∑ a, ‖z a‖ * ‖F a‖ := by simpa only [norm_mul] using norm_sum_le _ (fun a => z a * F a)
      _ ≤ ∑ a : Fin p.length → physicalSYKLabels n m, (∏ i, v (a i)) * D := by
        apply Finset.sum_le_sum
        intro a _
        rw [← hnz]
        exact mul_le_mul_of_nonneg_left (physical_syk_placement_trace_norm_bound _ _) (norm_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul, ← Fintype.sum_pow, replica_pairing_size p hp rfl]
        exact mul_comm _ _
  have hc := replica_pairing_count d (List.finRange (2*d)) (by simp)
  have H := list_norm_sum_map_sub_le (replicaPairings (List.finRange (2*d))).attach
    (fun p => ∑ a : Fin p.val.length → physicalSYKLabels n m,
      (∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)) *
        (orderedFactors (fun j => physicalSYKWordMonomial (colours j)
          (a ((replicaPairingEndpoints p.val p.property).symm j).1))).trace)
    (fun _ => 0) (D * V^d) (fun p _ => by simpa only [sub_zero] using h p.val p.property)
  simpa only [List.map_const', List.sum_replicate, nsmul_zero, sub_zero, List.length_attach,
    hc, mul_assoc, D, V, v] using H

theorem physical_syk_even_word_mean_bound {n m r d : ℕ} (J Jhat : ℝ)
    (colours : Fin (2*d) → PhysicalGaussianColours r) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    ‖∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m‖ ≤
      ((2*d-1).doubleFactorial : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) * V^d :=
  physical_syk_placement_even_word_mean_bound (n := n) (m := m) J Jhat (Sum.inl ∘ colours)

#print axioms physical_syk_even_word_mean_bound

end SixBirdsBH.Replica
