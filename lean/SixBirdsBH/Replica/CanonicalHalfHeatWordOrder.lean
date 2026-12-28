import SixBirdsBH.Replica.CanonicalHalfHeatInsertion

/-! Ordered expansion of the two-interaction coefficient into its
three free-heat segments on the same tracial source. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private def insertionRec {A : Type*} [Semiring A] (U V : A) : ℕ → ℕ → A
  | 0,j => if j=0 then 1 else 0
  | k+1,0 => U*insertionRec U V k 0
  | k+1,j+1 => U*insertionRec U V k (j+1) + V*insertionRec U V k j

private def markedWordSum {A : Type*} [Semiring A] (f : Fin 3 → A) (k j : ℕ) : A :=
  ∑ l : Fin k → Fin 3, if (List.ofFn l).count 2 = j then orderedFactors (f ∘ l) else 0

private theorem marked_word_sum_eq {A : Type*} [Semiring A] (f : Fin 3 → A) (k j : ℕ) :
    markedWordSum f k j = insertionRec (f 0+f 1) (f 2) k j := by
  classical
  induction k generalizing j with
  | zero =>
    letI : Unique (Fin 0 → Fin 3) := ⟨⟨Fin.elim0⟩,fun _ => funext (fun i => Fin.elim0 i)⟩
    simp [markedWordSum,insertionRec,orderedFactors,eq_comm]
  | succ k ih =>
    unfold markedWordSum
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin 3)).sum_comp,Fintype.sum_prod_type]
    have hword (a : Fin 3) (l : Fin k → Fin 3) :
        orderedFactors (f ∘ Fin.cons (α := fun _ : Fin (k+1) => Fin 3) a l) =
          f a*orderedFactors (f ∘ l) := by
      simp [orderedFactors,List.ofFn_succ,Function.comp_def]
    have hcount (a : Fin 3) (l : Fin k → Fin 3) :
        (List.ofFn (Fin.cons (α := fun _ : Fin (k+1) => Fin 3) a l)).count 2 =
          (List.ofFn l).count 2 + if a=2 then 1 else 0 := by
      simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.count_cons,beq_iff_eq]
    change (∑ a : Fin 3, ∑ l : Fin k → Fin 3,
      if (List.ofFn (Fin.cons (α := fun _ : Fin (k+1) => Fin 3) a l)).count 2 = j then
        orderedFactors (f ∘ Fin.cons (α := fun _ : Fin (k+1) => Fin 3) a l)
      else 0) = _
    simp only [hcount,hword,Fin.sum_univ_three]
    have h₀ : (0 : Fin 3) ≠ 2 := by decide
    have h₁ : (1 : Fin 3) ≠ 2 := by decide
    simp only [h₀,h₁,if_false,if_true,add_zero]
    have hmul (a : A) (l : Fin k → Fin 3) (d : ℕ) :
        (if (List.ofFn l).count 2 = d then a*orderedFactors (f ∘ l) else 0) =
          a*(if (List.ofFn l).count 2 = d then orderedFactors (f ∘ l) else 0) := by
      split <;> simp
    cases j with
    | zero =>
      simp only [Nat.succ_ne_zero,if_false,sum_const_zero,add_zero,hmul,← Finset.mul_sum]
      change f 0*markedWordSum f k 0+f 1*markedWordSum f k 0 = _
      rw [ih,insertionRec,add_mul]
    | succ j =>
      simp only [Nat.add_one,Nat.succ.injEq,hmul,← Finset.mul_sum]
      change f 0*markedWordSum f k (j+1)+f 1*markedWordSum f k (j+1)+
        f 2*markedWordSum f k j = _
      rw [ih,ih,insertionRec,add_mul]

private theorem insertion_rec_zero {A : Type*} [Semiring A] (U V : A) (n : ℕ) :
    insertionRec U V n 0 = U^n := by
  induction n with
  | zero => simp [insertionRec]
  | succ n ih => rw [insertionRec,ih,pow_succ']

private theorem insertion_rec_one {A : Type*} [Semiring A] (U V : A) (n : ℕ) :
    insertionRec U V (n+1) 1 = ∑ i ∈ range (n+1), U^i*V*U^(n-i) := by
  induction n with
  | zero => simp [insertionRec]
  | succ n ih =>
    rw [insertionRec,ih,insertion_rec_zero,Finset.sum_range_succ'
      (fun i => U^i*V*U^(n+1-i)) (n+1)]
    simp only [pow_zero,one_mul,Nat.sub_zero,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.succ_sub_succ_eq_sub,pow_succ']
    simp only [mul_assoc]

private theorem insertion_rec_two {A : Type*} [Semiring A] (U V : A) (n : ℕ) :
    insertionRec U V (n+2) 2 =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), U^i*V*U^j*V*U^(n-i-j) := by
  induction n with
  | zero => simp [insertionRec]
  | succ n ih =>
    change insertionRec U V (n+2+1) 2 = _
    rw [insertionRec,ih,insertion_rec_one U V (n+1),Finset.sum_range_succ'
      (fun i => ∑ j ∈ range (n+1-i+1), U^i*V*U^j*V*U^(n+1-i-j)) (n+1)]
    simp only [Nat.add_sub_add_right,pow_succ',pow_zero,one_mul,Nat.sub_zero,Finset.mul_sum,mul_assoc]

/-- Every cyclic placement is retained in the finite coefficient.
The free-segment length on either side of the two shared insertions
is an actual matrix-product order. -/
theorem canonical_half_insertion_ordered_power (lam β Φ g : ℝ) (n : ℕ) :
    let U : SynchronizedAlgebra 3 := (β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)) •
      (FreeAlgebra.ι ℝ 0+FreeAlgebra.ι ℝ 1)
    let V : SynchronizedAlgebra 3 := (-β*g*canonicalHeatInteractionScale lam (1/2)) •
      FreeAlgebra.ι ℝ 2
    halfInsertionPower lam β Φ g (n+2) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
        canonicalHeatTrace lam (1/2) (U^i*V*U^j*V*U^(n-i-j)) := by
  classical
  let f (a : Fin 3) := canonicalHeatWeight lam (1/2) β Φ g a • FreeAlgebra.ι ℝ a
  let τ := canonicalHeatTrace lam (1/2)
  have he : halfInsertionPower lam β Φ g (n+2) = τ (markedWordSum f (n+2) 2) := by
    unfold halfInsertionPower
    unfold markedWordSum
    rw [map_sum]
    simp only [apply_ite,LinearMap.map_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    change ((List.ofFn l).map f).prod = orderedFactors (f ∘ l)
    rw [List.map_ofFn]
    rfl
  rw [he,marked_word_sum_eq,insertion_rec_two,map_sum]
  simp only [map_sum,f,canonicalHeatWeight,if_neg (show (0 : Fin 3) ≠ 2 by decide),
    if_neg (show (1 : Fin 3) ≠ 2 by decide),← smul_add]
  rfl

/-- The two-insertion trace retains all cuts of the free segment
outside the insertions. Cyclicity puts those cuts at the same value. -/
theorem canonical_half_insertion_cyclic_power (lam β Φ g : ℝ) (hlam : 0 < lam) (n : ℕ) :
    let U : SynchronizedAlgebra 3 := (β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)) •
      (FreeAlgebra.ι ℝ 0+FreeAlgebra.ι ℝ 1)
    let V : SynchronizedAlgebra 3 := (-β*g*canonicalHeatInteractionScale lam (1/2)) •
      FreeAlgebra.ι ℝ 2
    halfInsertionPower lam β Φ g (n+2) =
      ∑ j ∈ range (n+1), (n-j+1 : ℕ) *
        canonicalHeatTrace lam (1/2) (U^(n-j)*V*U^j*V) := by
  let U : SynchronizedAlgebra 3 := (β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)) •
      (FreeAlgebra.ι ℝ 0+FreeAlgebra.ι ℝ 1)
  let V : SynchronizedAlgebra 3 := (-β*g*canonicalHeatInteractionScale lam (1/2)) •
      FreeAlgebra.ι ℝ 2
  let τ := canonicalHeatTrace lam (1/2)
  let f (j : ℕ) := τ (U^(n-j)*V*U^j*V)
  have hcyc := (canonical_heat_trace_positive_cyclic lam (1/2) hlam (by norm_num)).2.2
  have h (i j : ℕ) (hi : i ∈ range (n+1)) (hj : j ∈ range (n-i+1)) :
      τ (U^i*V*U^j*V*U^(n-i-j)) = f j := by
    have h₀ := Finset.mem_range.mp hi
    have h₁ := Finset.mem_range.mp hj
    calc
      _ = τ (U^(n-i-j)*(U^i*V*U^j*V)) := hcyc _ _
      _ = τ ((U^(n-i-j)*U^i)*V*U^j*V) := by simp only [mul_assoc]
      _ = _ := by
        rw [← pow_add,show n-i-j+i = n-j by omega]
  have hsum (i : ℕ) (hi : i ∈ range (n+1)) :
      (∑ j ∈ range (n-i+1), f j) = ∑ j ∈ range (n+1), if i+j≤n then f j else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext j
    have h₀ := Finset.mem_range.mp hi
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  change halfInsertionPower lam β Φ g (n+2) =
    ∑ j ∈ range (n+1), ((n-j+1 : ℕ) : ℝ) * f j
  rw [canonical_half_insertion_ordered_power]
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl fun j hj => h i j hi hj
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j≤n then f j else 0 :=
      Finset.sum_congr rfl hsum
    _ = ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), if i+j≤n then f j else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      have hset : (range (n+1)).filter (fun i => i+j≤n) = range (n-j+1) := by
        ext i
        have h₂ := Finset.mem_range.mp hj
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      rw [hset,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

#print axioms canonical_half_insertion_ordered_power
#print axioms canonical_half_insertion_cyclic_power

end SixBirdsBH.Replica
