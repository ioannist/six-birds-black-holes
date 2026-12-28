import SixBirdsBH.Replica.PhysicalReplicaPolynomial
import SixBirdsBH.Replica.PhysicalOverlap

/-! Collision prices for the physical source support distribution. A pair
chooses its original source label with its original covariance weight. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

def physicalSYKObservedSupport {n m : ℕ} : physicalSYKLabels n m → Finset (MajoranaLabel n)
  | .inl s => s.val
  | .inr (.inl _) => ∅
  | .inr (.inr (s,_)) => s.val

def physicalSYKComplementarySupport {n m : ℕ} : physicalSYKLabels n m → Finset (MajoranaLabel m)
  | .inl _ => ∅
  | .inr (.inl t) => t.val
  | .inr (.inr (_,t)) => t.val

private theorem weighted_uniform_overlap {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (k : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    (Fintype.card I : ℝ) * (∑ t : {u : Finset I // u.card = k},
      if Disjoint s t.val then 0 else v) ≤
      s.card * k * (∑ _ : {u : Finset I // u.card = k}, v) := by
  let T := {u : Finset I // u.card = k}
  have h := uniform_support_overlap_count k s
  have h' : (Fintype.card I : ℝ) * (∑ t : T, if Disjoint s t.val then 0 else 1) ≤
      s.card * (Fintype.card T : ℝ) * k := by
    push_cast at *
    exact_mod_cast h
  have hw (t : T) : (if Disjoint s t.val then 0 else v) =
      (if Disjoint s t.val then (0 : ℝ) else 1) * v := by
    split <;> simp
  simp_rw [hw, ← Finset.sum_mul, mul_assoc]
  rw [← mul_assoc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc
    _ ≤ (s.card * (Fintype.card T : ℝ) * k) * v := mul_le_mul_of_nonneg_right h' hv
    _ = _ := by ring

theorem physical_syk_observed_collision {n m : ℕ} (J Jhat : ℝ) (s : Finset (MajoranaLabel n)) :
    (2 * n : ℕ) * (∑ w : physicalSYKLabels n m,
      if Disjoint s (physicalSYKObservedSupport w) then 0 else physicalSYKVariance J Jhat w) ≤
      (4 * s.card) * (∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w) := by
  classical
  let v (k : ℕ) := J^2 * 6 / (16 * ((2*k : ℕ) : ℝ)^4)
  let z := Jhat^2 * 4 / (64 * (((2*n : ℕ) : ℝ) * ((2*m : ℕ) : ℝ))^2)
  have h4 := weighted_uniform_overlap s 4 (v n) (by dsimp [v]; positivity)
  have h2 := weighted_uniform_overlap s 2 z (by dsimp [z]; positivity)
  have hcard : Fintype.card (MajoranaLabel n) = 2*n := by simp [MajoranaLabel, mul_comm]
  rw [hcard] at h4 h2
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, physicalSYKObservedSupport,
    physicalSYKVariance, Finset.disjoint_empty_right, if_true, Finset.sum_const_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod] at *
  rw [Nat.cast_mul (Fintype.card (MajoranaSupport n 2)) (Fintype.card (MajoranaSupport m 2))]
  change ((2*n : ℕ) : ℝ) *
    ((∑ t : MajoranaSupport n 4, if Disjoint s t.val then 0 else v n) +
      (0 + ∑ t : MajoranaSupport n 2, ∑ _ : MajoranaSupport m 2,
        if Disjoint s t.val then 0 else z)) ≤
      4 * (s.card : ℝ) *
        (Fintype.card (MajoranaSupport n 4) * v n +
          (Fintype.card (MajoranaSupport m 4) * v m +
            Fintype.card (MajoranaSupport n 2) * Fintype.card (MajoranaSupport m 2) * z))
  simp only [zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hz := mul_le_mul_of_nonneg_right h2
    (show (0 : ℝ) ≤ (Fintype.card (MajoranaSupport m 2) : ℝ) by positivity)
  rw [show (∑ x : MajoranaSupport n 2, (Fintype.card (MajoranaSupport m 2) : ℝ) *
      (if Disjoint s x.val then 0 else z)) =
      (Fintype.card (MajoranaSupport m 2) : ℝ) *
        (∑ x : MajoranaSupport n 2, if Disjoint s x.val then 0 else z) by rw [Finset.mul_sum]]
  push_cast at *
  nlinarith [show 0 ≤ (Fintype.card (MajoranaSupport m 4) : ℝ) * v m * s.card by
    dsimp [v]; positivity,
    show 0 ≤ (Fintype.card (MajoranaSupport n 2) : ℝ) *
      Fintype.card (MajoranaSupport m 2) * z * s.card by dsimp [z]; positivity]

theorem physical_syk_complementary_collision {n m : ℕ} (J Jhat : ℝ)
    (s : Finset (MajoranaLabel m)) :
    (2 * m : ℕ) * (∑ w : physicalSYKLabels n m,
      if Disjoint s (physicalSYKComplementarySupport w) then 0 else physicalSYKVariance J Jhat w) ≤
      (4 * s.card) * (∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w) := by
  classical
  let e : physicalSYKLabels n m ≃ physicalSYKLabels m n :=
    (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).sumCongr (Equiv.prodComm _ _)) |>.trans
      (Equiv.sumAssoc _ _ _)
  have hs (w : physicalSYKLabels n m) :
      physicalSYKObservedSupport (e w) = physicalSYKComplementarySupport w := by
    rcases w with w | w | ⟨a,b⟩ <;> rfl
  have hv (w : physicalSYKLabels n m) :
      physicalSYKVariance J Jhat (e w) = physicalSYKVariance J Jhat w := by
    rcases w with w | w | ⟨a,b⟩
    · rfl
    · rfl
    · simp [e, physicalSYKVariance]
      ring
  have h := physical_syk_observed_collision (n := m) (m := n) J Jhat s
  rw [← e.sum_comp (fun w => if Disjoint s (physicalSYKObservedSupport w) then 0 else
    physicalSYKVariance J Jhat w), ← e.sum_comp (physicalSYKVariance J Jhat)] at h
  simpa only [hs,hv] using h

def physicalSYKSupportsDisjoint {n m : ℕ} (a b : physicalSYKLabels n m) : Prop :=
  Disjoint (physicalSYKObservedSupport a) (physicalSYKObservedSupport b) ∧
    Disjoint (physicalSYKComplementarySupport a) (physicalSYKComplementarySupport b)

instance {n m : ℕ} (a b : physicalSYKLabels n m) : Decidable (physicalSYKSupportsDisjoint a b) := by
  unfold physicalSYKSupportsDisjoint
  infer_instance

/-- Sum of the original variances of the source labels which intersect
either support of a fixed term. The price needs no division by the
total variance, so it remains valid at zero coupling. -/
theorem physical_syk_pair_collision {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat : ℝ) (a : physicalSYKLabels n m) :
    ∑ b : physicalSYKLabels n m,
        (if physicalSYKSupportsDisjoint a b then 0 else physicalSYKVariance J Jhat b) ≤
      (32 / ((2 * min n m : ℕ) : ℝ)) * (∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b) := by
  classical
  let v (b : physicalSYKLabels n m) := physicalSYKVariance J Jhat b
  let A (b : physicalSYKLabels n m) := physicalSYKObservedSupport b
  let B (b : physicalSYKLabels n m) := physicalSYKComplementarySupport b
  let W := ∑ b, v b
  let XA := ∑ b, if Disjoint (A a) (A b) then 0 else v b
  let XB := ∑ b, if Disjoint (B a) (B b) then 0 else v b
  have hv (b) : 0 ≤ v b := by
    rcases b with b | b | b <;> dsimp [v, physicalSYKVariance] <;> positivity
  have ha : (A a).card ≤ 4 := by
    rcases a with s | t | ⟨s,t⟩ <;> simp [A, physicalSYKObservedSupport]
  have hb : (B a).card ≤ 4 := by
    rcases a with s | t | ⟨s,t⟩ <;> simp [B, physicalSYKComplementarySupport]
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ => hv b
  have hA := physical_syk_observed_collision (n := n) (m := m) J Jhat (A a)
  have hB := physical_syk_complementary_collision (n := n) (m := m) J Jhat (B a)
  change ((2*n : ℕ) : ℝ) * XA ≤ 4 * ((A a).card : ℝ) * W at hA
  change ((2*m : ℕ) : ℝ) * XB ≤ 4 * ((B a).card : ℝ) * W at hB
  have hna : 0 < ((2*n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hn
  have hma : 0 < ((2*m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
  have hmin : 0 < ((2 * min n m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (lt_min hn hm)
  have lowerA : ((2 * min n m : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (min_le_left n m)
  have lowerB : ((2 * min n m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (min_le_right n m)
  have cap (K : ℕ) (X : ℝ) (s : ℕ) (hs : s ≤ 4) (hK : 0 < (K : ℝ))
      (hl : ((2 * min n m : ℕ) : ℝ) ≤ K) (hX : (K : ℝ) * X ≤ 4 * (s : ℝ) * W) :
      X ≤ (16 / ((2 * min n m : ℕ) : ℝ)) * W := by
    have hc : 4 * (s : ℝ) * W ≤ 16 * W := by
      apply mul_le_mul_of_nonneg_right _ hW
      have hs' : (s : ℝ) ≤ 4 := by exact_mod_cast hs
      linarith
    have hscale := (le_div_iff₀ hK).mpr (by simpa only [mul_comm _ X] using hX.trans hc)
    rw [div_mul_eq_mul_div]
    exact hscale.trans (div_le_div_of_nonneg_left (by positivity) hmin hl)
  calc
    _ ≤ XA + XB := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      change (if Disjoint (A a) (A b) ∧ Disjoint (B a) (B b) then 0 else v b) ≤ _
      by_cases h : Disjoint (A a) (A b) <;> by_cases q : Disjoint (B a) (B b) <;>
        simp [h,q,hv b]
    _ ≤ _ := by
      change XA + XB ≤ (32 / ((2 * min n m : ℕ) : ℝ)) * W
      have h := add_le_add (cap _ XA _ ha hna lowerA hA) (cap _ XB _ hb hma lowerB hB)
      refine h.trans_eq ?_
      ring

#print axioms physical_syk_observed_collision
#print axioms physical_syk_complementary_collision
#print axioms physical_syk_pair_collision

private theorem product_weight_two_fibers {C I : Type*} [Fintype C] [Fintype I]
    [DecidableEq C] [DecidableEq I] (v : I → ℝ) (i j : C) (hij : i ≠ j) (x y : I) :
    (∑ a ∈ (Finset.univ : Finset (C → I)).filter (fun a => a i = x ∧ a j = y),
        ∏ l, v (a l)) =
      v x * v y * (∑ z, v z)^(Fintype.card C - 2) := by
  let t (l : C) : Finset I := if l = i then {x} else if l = j then {y} else Finset.univ
  have ht : Fintype.piFinset t = (Finset.univ : Finset (C → I)).filter (fun a => a i = x ∧ a j = y) := by
    ext a
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by simpa [t] using h i, by simpa [t, hij.symm] using h j⟩
    · rintro ⟨hi,hj⟩ l
      by_cases hl : l = i
      · subst l; simp [t,hi]
      · by_cases hk : l = j
        · subst l; simp [t,hl,hj]
        · simp [t,hl,hk]
  rw [← ht, ← Finset.prod_univ_sum (f := fun _ z => v z)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [t, if_pos rfl, if_neg hij.symm, if_true, Finset.sum_singleton]
  have he : (∏ l ∈ (Finset.univ.erase i).erase j, ∑ z ∈ t l, v z) =
      (∑ z, v z)^(Fintype.card C - 2) := by
    have hc : ((Finset.univ.erase i).erase j).card = Fintype.card C - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    rw [← hc]
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro l hl
    have hlj := (Finset.mem_erase.mp hl).1
    have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [t,hli,hlj]
  rw [he]
  ring

private theorem product_weight_pair {C I : Type*} [Fintype C] [Fintype I]
    [DecidableEq C] [DecidableEq I] (v : I → ℝ) (i j : C) (hij : i ≠ j) (g : I → I → ℝ) :
    (∑ a : C → I, (∏ l, v (a l)) * g (a i) (a j)) =
      (∑ x, ∑ y, v x * v y * g x y) * (∑ z, v z)^(Fintype.card C - 2) := by
  calc
    _ = ∑ a : C → I, ∑ x, ∑ y,
        if a i = x ∧ a j = y then (∏ l, v (a l)) * g x y else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      calc
        _ = ∑ y, if a i = a i ∧ a j = y then (∏ l, v (a l)) * g (a i) y else 0 := by
          apply Finset.sum_eq_single (a i)
          · intro x _ hx
            simp [Ne.symm hx]
          · simp
        _ = _ := by simp
    _ = ∑ x, ∑ y, ∑ a : C → I,
        if a i = x ∧ a j = y then (∏ l, v (a l)) * g x y else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [← Finset.sum_filter, ← Finset.sum_mul, product_weight_two_fibers v i j hij]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem physical_syk_allocation_collision {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat : ℝ) :
    let v := physicalSYKVariance (n := n) (m := m) J Jhat
    let V := ∑ b, v b
    (∑ a : Fin k → physicalSYKLabels n m,
      if ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (a i) (a j) then 0 else ∏ l, v (a l)) ≤
      (k : ℝ)^2 * (32 / ((2 * min n m : ℕ) : ℝ)) * V^k := by
  classical
  let v := physicalSYKVariance (n := n) (m := m) J Jhat
  let V := ∑ b, v b
  let price := 32 / ((2 * min n m : ℕ) : ℝ)
  let bad (x y : physicalSYKLabels n m) : ℝ := if physicalSYKSupportsDisjoint x y then 0 else 1
  let weight (a : Fin k → physicalSYKLabels n m) := ∏ l, v (a l)
  have hv (b) : 0 ≤ v b := by rcases b with b | b | b <;> dsimp [v, physicalSYKVariance] <;> positivity
  have hw (a) : 0 ≤ weight a := Finset.prod_nonneg fun l _ => hv (a l)
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => hv b
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hbound (x) : (∑ y, v y * bad x y) ≤ price * V := by
    have h := physical_syk_pair_collision hn hm J Jhat x
    simpa [bad, v, V, price, mul_ite] using h
  have hpair (i j : Fin k) (hij : i ≠ j) :
      (∑ a, weight a * bad (a i) (a j)) ≤ price * V^k := by
    have hk : 2 ≤ k := by
      have h := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,j,hij⟩⟩
      simpa using h
    rw [show (∑ a, weight a * bad (a i) (a j)) =
      (∑ x, ∑ y, v x * v y * bad x y) * V^(k-2) by
        simpa [weight, V] using product_weight_pair v i j hij bad]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (physicalSYKLabels n m)))
      (fun x _ => mul_le_mul_of_nonneg_left (hbound x) (hv x))
    simp_rw [Finset.mul_sum] at h
    have h' : (∑ x, ∑ y, v x * v y * bad x y) ≤ price * V^2 := by
      simp_rw [mul_assoc]
      refine h.trans_eq ?_
      rw [← Finset.sum_mul]
      change V * (price * V) = _
      ring
    refine (mul_le_mul_of_nonneg_right h' (pow_nonneg hV _)).trans_eq ?_
    rw [mul_assoc, ← pow_add, show 2 + (k-2) = k by omega]
  calc
    _ ≤ ∑ a, ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else weight a * bad (a i) (a j) := by
      apply Finset.sum_le_sum
      intro a _
      have hnonneg (i j : Fin k) : 0 ≤ (if i = j then 0 else weight a * bad (a i) (a j)) := by
        split
        · exact le_rfl
        · exact mul_nonneg (hw a) (by unfold bad; split <;> positivity)
      split
      · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)
      · rename_i hbad
        push_neg at hbad
        obtain ⟨i,j,hij,hdis⟩ := hbad
        calc
          weight a = (if i = j then 0 else weight a * bad (a i) (a j)) := by simp [bad,hij,hdis]
          _ ≤ ∑ j : Fin k, if i = j then 0 else weight a * bad (a i) (a j) :=
            Finset.single_le_sum (fun j _ => hnonneg i j) (Finset.mem_univ j)
          _ ≤ _ := Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ i)
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ a, if i = j then 0 else weight a * bad (a i) (a j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, price * V^k := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i = j
      · simpa [h] using mul_nonneg hprice (pow_nonneg hV k)
      · simpa [h] using hpair i j h
    _ = _ := by simp [price, V, v]; ring

/-- A common covariance-weighted comparison for all Wick-pair
allocations. The exact good-allocation identity leaves only the
intersecting supports to charge. -/
theorem physical_syk_weighted_allocation_comparison {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (J Jhat D : ℝ) (hD : 0 ≤ D)
    (F G : (Fin k → physicalSYKLabels n m) → ℂ)
    (hF : ∀ a, ‖F a‖ ≤ D) (hG : ∀ a, ‖G a‖ ≤ D)
    (hagree : ∀ a, (∀ i j, i ≠ j → physicalSYKSupportsDisjoint (a i) (a j)) → F a = G a) :
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let z (a : Fin k → physicalSYKLabels n m) := ∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)
    ‖(∑ a, z a * F a) - ∑ a, z a * G a‖ ≤
      2*D*(k : ℝ)^2*(32 / ((2 * min n m : ℕ) : ℝ))*V^k := by
  classical
  dsimp only
  let z (a : Fin k → physicalSYKLabels n m) :=
    ∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)
  let weight (a : Fin k → physicalSYKLabels n m) :=
    ∏ i, physicalSYKVariance J Jhat (a i)
  let Good (a : Fin k → physicalSYKLabels n m) :=
    ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (a i) (a j)
  have hnz (a) : ‖z a‖ = weight a := by
    unfold z weight
    rw [Complex.norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    change ‖((physicalSYKVariance J Jhat (a i) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (physicalSYKNonnegativeVariance J Jhat (a i)).coe_nonneg
  have hpoint (a) : ‖z a * (F a - G a)‖ ≤ 2*D*(if Good a then 0 else weight a) := by
    by_cases h : Good a
    · simp [h, hagree a h]
    · simp only [norm_mul, hnz, if_neg h]
      calc
        _ ≤ weight a * (D + D) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hF a) (hG a)))
            (by rw [← hnz]; exact norm_nonneg _)
        _ = _ := by ring
  have hcoll := physical_syk_allocation_collision (n := n) (m := m) (k := k) hn hm J Jhat
  change ‖(∑ a, z a * F a) - ∑ a, z a * G a‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a, ‖z a * (F a - G a)‖ := norm_sum_le _ _
    _ ≤ 2*D*(∑ a, if Good a then 0 else weight a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => hpoint a)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcoll (show 0 ≤ 2*D by positivity)).trans_eq (by ring)

#print axioms physical_syk_allocation_collision

end SixBirdsBH.Replica
