import SixBirdsBH.Replica.Gravitational.GradedTfdInteraction

/-!
# Arbitrary-Rank Separated Disk-Overlap Contraction and Ordinary Replica Cycles

Establishes the finite algebraic bridge between separated two-factor amplitudes
`X = ∑ α, c α • (A_ α ⊗ₖ B_ α)` and ordinary replica cycle contractions:
1. `separated_replicaCycleContraction_expansion` and `separated_replica_cycle_expansion`:
   for every integer replica length `n + 1 ≥ 1`, expands `Tr((physicalTFDGram X)^(n+1))`
   into products of factor-1 (`finRotate (n + 1)`-shifted) and factor-2 (`id`-paired)
   overlaps `Tr((A_ (γ r))ᴴ * A_ (α (finRotate (n + 1) r))) * Tr((B_ (γ r))ᴴ * B_ (α r))`.
2. `cycle_orientation_n3_witness`: explicit `n = 3` (`n + 1 = 3`) three-copy matrix witness
   verifying that the literal `finRotate 3` orientation agrees with `replicaCycleContraction`
   and is strictly distinct from the inverse `(finRotate 3).symm` cycle (which `n = 2` cannot
   distinguish).
3. `replicaCycleMultilinear`: `2(n+1)`-linear continuous map of operator norm `≤ 1` yielding
   the general integer-replica truncation bound `(1 + ε)^(2*(n+1)) - 1` via
   `JtCoupledTfdReplica.jt_tfd_dyson_cap_and_f22_error`.
4. `separated_f22_eight_overlap_expansion`: literal eight-overlap product for two disjoint
   2-cycles.
5. `ordinary_vs_graded_swap_contrast`: explicit witness separating ordinary Hilbert swaps
   (`Tr(ρ^(n+1))`, retaining odd-odd Schmidt blocks with positive sign) from bare graded swaps
   (`Tr(Γ^n ρ^(n+1))`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Separated Amplitudes and Ordinary Replica Cycle Contractions -/

section SeparatedCycle

/-- Finite separated two-factor amplitude `∑ α, c α • (A_ α ⊗ₖ B_ α)`. -/
def separatedAmplitude {A B ι : Type*} [Fintype ι]
    (c : ι → ℂ) (A_ : ι → Matrix A A ℂ) (B_ : ι → Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ α : ι, c α • Matrix.kroneckerMap (· * ·) (A_ α) (B_ α)

/-- Ordinary `(n + 1)`-copy replica cycle contraction with `finRotate (n + 1)` on factor `A`
and diagonal pairing on factor `B`, allowing distinct ket/bra matrices `(K r, L r)` per copy. -/
def replicaCycleContraction {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (K L : Fin (n + 1) → Matrix (A × B) (A × B) ℂ) : ℂ :=
  ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
    ∏ r : Fin (n + 1),
      K r ((x r).1, (y r).1) ((x r).2, (y r).2) *
      star (L r ((x (finRotate (n + 1) r)).1, (y r).1) ((x (finRotate (n + 1) r)).2, (y r).2))

/-- On identical ket/bra amplitudes `K r = L r = X`, `replicaCycleContraction` equals
`(physicalTFDGram X ^ (n + 1)).trace`. -/
theorem replicaCycleContraction_eq_physicalTFDGram_pow_trace
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (n : ℕ) (X : Matrix (A × B) (A × B) ℂ) :
    replicaCycleContraction n (fun _ => X) (fun _ => X) =
      ((physicalTFDGram X) ^ (n + 1)).trace := by
  have h := physical_tfd_replica_cycle X 1 n
  simp only [inv_one, one_smul, one_pow, one_mul] at h
  exact h.symm

/-- Recursive matrix chain `∏_{r=0}^n (R_{K r} * R_{L r}ᴴ)` representing an `(n + 1)`-copy cycle. -/
def replicaGramChain {A B : Type*} [Fintype A] [Fintype B] :
    (n : ℕ) → (Fin (n + 1) → Matrix (A × B) (A × B) ℂ) →
      (Fin (n + 1) → Matrix (A × B) (A × B) ℂ) → Matrix (A × A) (A × A) ℂ
  | 0, K, L => physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ
  | n + 1, K, L =>
      (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ) *
        replicaGramChain n (fun r => K r.succ) (fun r => L r.succ)

private theorem replicaGramChain_entry {A B : Type*} [Fintype A] [Fintype B] :
    ∀ (n : ℕ) (K L : Fin (n + 1) → Matrix (A × B) (A × B) ℂ) (u v : A × A),
      replicaGramChain n K L u v =
        ∑ x : Fin n → A × A,
          ∏ r : Fin (n + 1),
            (physicalVectorizedCut (K r) * (physicalVectorizedCut (L r))ᴴ)
              ((@Fin.cons _ (fun _ => A × A) u x) r)
              ((@Fin.snoc _ (fun _ => A × A) (@Fin.cons _ (fun _ => A × A) u x) v) r.succ)
  | 0, K, L, u, v => by
      letI : Unique (Fin 0 → A × A) := ⟨⟨Fin.elim0⟩, fun x => funext fun k => Fin.elim0 k⟩
      simp only [replicaGramChain, Fintype.sum_unique]
      rw [Fin.prod_univ_one]
      simp only [Fin.cons_zero]
      rw [show (Fin.succ (0 : Fin 1)) = Fin.last 1 from rfl, Fin.snoc_last]
  | n + 1, K, L, u, v => by
      unfold replicaGramChain
      rw [Matrix.mul_apply]
      symm
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => A × A).sum_comp, Fintype.sum_prod_type]
      symm
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [replicaGramChain_entry n (fun r => K r.succ) (fun r => L r.succ) w v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = ∏ r : Fin (n + 2),
        (physicalVectorizedCut (K r) * (physicalVectorizedCut (L r))ᴴ)
          ((@Fin.cons _ (fun _ => A × A) u (@Fin.cons _ (fun _ => A × A) w x)) r)
          ((@Fin.snoc _ (fun _ => A × A)
            (@Fin.cons _ (fun _ => A × A) u (@Fin.cons _ (fun _ => A × A) w x)) v) r.succ)
      symm
      rw [Fin.prod_univ_succ]
      symm
      refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg₂ _ (by simp) ?_
        rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc,
          Fin.cons_zero]
      · refine Finset.prod_congr rfl fun r _ => ?_
        refine congrArg₂ _ (by simp) ?_
        rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ,
          ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ,
          ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ]

/-- Matrix-chain representation of `replicaCycleContraction`: equals `(replicaGramChain n K L).trace`. -/
theorem replicaCycleContraction_eq_chain_trace {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (K L : Fin (n + 1) → Matrix (A × B) (A × B) ℂ) :
    replicaCycleContraction n K L = (replicaGramChain n K L).trace := by
  unfold Matrix.trace replicaCycleContraction
  simp only [Matrix.diag_apply, replicaGramChain_entry]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => A × A).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  set ux : Fin (n + 1) → A × A := @Fin.cons _ (fun _ => A × A) u x
  have hrot : ∀ r : Fin (n + 1),
      (@Fin.snoc _ (fun _ => A × A) ux u) r.succ = ux (finRotate (n + 1) r) := by
    intro r
    by_cases hr : (r : ℕ) < n
    · let r' : Fin (n + 1) := ⟨(r : ℕ) + 1, by omega⟩
      have hs : r.succ = r'.castSucc := Fin.ext rfl
      rw [hs, Fin.snoc_castSucc, finRotate_of_lt hr]
    · have hrl : r = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
      subst r
      rw [finRotate_last, Fin.succ_last, Fin.snoc_last]
      simp [ux]
  have hprod :
      (∏ r : Fin (n + 1),
        (physicalVectorizedCut (K r) * (physicalVectorizedCut (L r))ᴴ)
          (ux r) ((@Fin.snoc _ (fun _ => A × A) ux u) r.succ)) =
      ∑ y : Fin (n + 1) → B × B, ∏ r : Fin (n + 1),
        K r ((ux r).1, (y r).1) ((ux r).2, (y r).2) *
        star (L r ((ux (finRotate (n + 1) r)).1, (y r).1)
                  ((ux (finRotate (n + 1) r)).2, (y r).2)) := by
    simp_rw [hrot]
    have hentry (r : Fin (n + 1)) :
        (physicalVectorizedCut (K r) * (physicalVectorizedCut (L r))ᴴ)
          (ux r) (ux (finRotate (n + 1) r)) =
        ∑ b : B × B,
          K r ((ux r).1, b.1) ((ux r).2, b.2) *
          star (L r ((ux (finRotate (n + 1) r)).1, b.1)
                    ((ux (finRotate (n + 1) r)).2, b.2)) := by
      simp [Matrix.mul_apply, physicalVectorizedCut, Matrix.conjTranspose_apply]
    simp_rw [hentry]
    exact Fintype.prod_sum (fun r (b : B × B) =>
      K r ((ux r).1, b.1) ((ux r).2, b.2) *
      star (L r ((ux (finRotate (n + 1) r)).1, b.1)
                ((ux (finRotate (n + 1) r)).2, b.2)))
  exact hprod.symm

/-- Helper: Hilbert–Schmidt inner product equals `Tr(Xᴴ * Y)`. -/
private theorem sum_mul_star_eq_trace_conjTranspose_mul {P : Type*} [Fintype P]
    (X Y : Matrix P P ℂ) :
    (∑ p : P × P, Y p.1 p.2 * star (X p.1 p.2)) = (Xᴴ * Y).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **General Separated Disk-Overlap Expansion** for arbitrary replica length `n + 1` and
potentially distinct separated amplitudes at each ket and bra slot. -/
theorem separated_replicaCycleContraction_expansion
    {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (n : ℕ)
    (c d : Fin (n + 1) → ι → ℂ)
    (A_ C_ : Fin (n + 1) → ι → Matrix A A ℂ)
    (B_ D_ : Fin (n + 1) → ι → Matrix B B ℂ) :
    replicaCycleContraction n
        (fun r => separatedAmplitude (c r) (A_ r) (B_ r))
        (fun r => separatedAmplitude (d r) (C_ r) (D_ r)) =
      ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
        (∏ r : Fin (n + 1), c r (α r) * star (d r (γ r))) *
        ∏ r : Fin (n + 1),
          ((C_ r (γ r))ᴴ * A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))).trace *
          ((D_ r (γ r))ᴴ * B_ r (α r)).trace := by
  unfold replicaCycleContraction separatedAmplitude
  have hcopy (x : Fin (n + 1) → A × A) (y : Fin (n + 1) → B × B) :
      (∏ r : Fin (n + 1),
        (∑ a : ι, c r a • Matrix.kroneckerMap (· * ·) (A_ r a) (B_ r a))
            ((x r).1, (y r).1) ((x r).2, (y r).2) *
        star ((∑ g : ι, d r g • Matrix.kroneckerMap (· * ·) (C_ r g) (D_ r g))
            ((x (finRotate (n + 1) r)).1, (y r).1) ((x (finRotate (n + 1) r)).2, (y r).2))) =
      ∑ p : Fin (n + 1) → ι × ι,
        ∏ r : Fin (n + 1),
          (c r (p r).1 * star (d r (p r).2)) *
          (A_ r (p r).1 (x r).1 (x r).2 *
            star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
          (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2)) := by
    have hpt (r : Fin (n + 1)) :
        (∑ a : ι, c r a • Matrix.kroneckerMap (· * ·) (A_ r a) (B_ r a))
            ((x r).1, (y r).1) ((x r).2, (y r).2) *
        star ((∑ g : ι, d r g • Matrix.kroneckerMap (· * ·) (C_ r g) (D_ r g))
            ((x (finRotate (n + 1) r)).1, (y r).1) ((x (finRotate (n + 1) r)).2, (y r).2)) =
        ∑ q : ι × ι,
          (c r q.1 * star (d r q.2)) *
          (A_ r q.1 (x r).1 (x r).2 *
            star (C_ r q.2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
          (B_ r q.1 (y r).1 (y r).2 * star (D_ r q.2 (y r).1 (y r).2)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        star_sum, star_mul']
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hpt]
    exact Fintype.prod_sum _
  simp_rw [hcopy]
  let pairEquiv : (Fin (n + 1) → ι × ι) ≃ (Fin (n + 1) → ι) × (Fin (n + 1) → ι) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  calc
    ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
        ∑ p : Fin (n + 1) → ι × ι,
          ∏ r : Fin (n + 1),
            (c r (p r).1 * star (d r (p r).2)) *
            (A_ r (p r).1 (x r).1 (x r).2 *
              star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
            (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2))
      = ∑ p : Fin (n + 1) → ι × ι,
          ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
            ∏ r : Fin (n + 1),
              (c r (p r).1 * star (d r (p r).2)) *
              (A_ r (p r).1 (x r).1 (x r).2 *
                star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
              (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2)) := by
        calc
          ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B, ∑ p : Fin (n + 1) → ι × ι,
              ∏ r : Fin (n + 1),
                (c r (p r).1 * star (d r (p r).2)) *
                (A_ r (p r).1 (x r).1 (x r).2 *
                  star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
                (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2))
            = ∑ x : Fin (n + 1) → A × A, ∑ p : Fin (n + 1) → ι × ι, ∑ y : Fin (n + 1) → B × B,
                ∏ r : Fin (n + 1),
                  (c r (p r).1 * star (d r (p r).2)) *
                  (A_ r (p r).1 (x r).1 (x r).2 *
                    star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
                  (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ q : (Fin (n + 1) → ι) × (Fin (n + 1) → ι),
          (∏ r : Fin (n + 1), c r (q.1 r) * star (d r (q.2 r))) *
          ∏ r : Fin (n + 1),
            ((C_ r (q.2 r))ᴴ * A_ (finRotate (n + 1) r) (q.1 (finRotate (n + 1) r))).trace *
            ((D_ r (q.2 r))ᴴ * B_ r (q.1 r)).trace := by
        rw [← pairEquiv.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        set α : Fin (n + 1) → ι := fun r => (p r).1
        set γ : Fin (n + 1) → ι := fun r => (p r).2
        have hfactor (x : Fin (n + 1) → A × A) (y : Fin (n + 1) → B × B) :
            (∏ r : Fin (n + 1),
              (c r (α r) * star (d r (γ r))) *
              (A_ r (α r) (x r).1 (x r).2 *
                star (C_ r (γ r) (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
              (B_ r (α r) (y r).1 (y r).2 * star (D_ r (γ r) (y r).1 (y r).2))) =
            (∏ r : Fin (n + 1), c r (α r) * star (d r (γ r))) *
            (∏ r : Fin (n + 1),
              A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))
                (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2 *
              star (C_ r (γ r) (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
            (∏ r : Fin (n + 1),
              B_ r (α r) (y r).1 (y r).2 * star (D_ r (γ r) (y r).1 (y r).2)) := by
          simp only [Finset.prod_mul_distrib]
          have hA_rot :
              (∏ r : Fin (n + 1), A_ r (α r) (x r).1 (x r).2) =
              ∏ r : Fin (n + 1), A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))
                (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2 :=
            (Equiv.prod_comp (finRotate (n + 1)) (fun r => A_ r (α r) (x r).1 (x r).2)).symm
          rw [hA_rot]
        have hsum_eq :
            (∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
              ∏ r : Fin (n + 1),
                (c r (p r).1 * star (d r (p r).2)) *
                (A_ r (p r).1 (x r).1 (x r).2 *
                  star (C_ r (p r).2 (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
                (B_ r (p r).1 (y r).1 (y r).2 * star (D_ r (p r).2 (y r).1 (y r).2))) =
            ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
              (∏ r : Fin (n + 1), c r (α r) * star (d r (γ r))) *
              (∏ r : Fin (n + 1),
                A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))
                  (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2 *
                star (C_ r (γ r) (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) *
              (∏ r : Fin (n + 1),
                B_ r (α r) (y r).1 (y r).2 * star (D_ r (γ r) (y r).1 (y r).2)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hfactor x y
        rw [hsum_eq]
        have hB_sum :
            (∑ y : Fin (n + 1) → B × B, ∏ r : Fin (n + 1),
              B_ r (α r) (y r).1 (y r).2 * star (D_ r (γ r) (y r).1 (y r).2)) =
            ∏ r : Fin (n + 1), ((D_ r (γ r))ᴴ * B_ r (α r)).trace := by
          rw [← Fintype.prod_sum (fun r (v : B × B) =>
            B_ r (α r) v.1 v.2 * star (D_ r (γ r) v.1 v.2))]
          exact Finset.prod_congr rfl fun r _ => sum_mul_star_eq_trace_conjTranspose_mul _ _
        simp_rw [← Finset.mul_sum, hB_sum, ← Finset.sum_mul]
        have hA_sum :
            (∑ x : Fin (n + 1) → A × A, ∏ r : Fin (n + 1),
              A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))
                (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2 *
              star (C_ r (γ r) (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) =
            ∏ r : Fin (n + 1),
              ((C_ r (γ r))ᴴ * A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))).trace := by
          let rotX : (Fin (n + 1) → A × A) ≃ (Fin (n + 1) → A × A) :=
            Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl (A × A))
          have hrew :
              (∑ x : Fin (n + 1) → A × A, ∏ r : Fin (n + 1),
                A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r))
                  (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2 *
                star (C_ r (γ r) (x (finRotate (n + 1) r)).1 (x (finRotate (n + 1) r)).2)) =
              ∑ u : Fin (n + 1) → A × A, ∏ r : Fin (n + 1),
                A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r)) (u r).1 (u r).2 *
                star (C_ r (γ r) (u r).1 (u r).2) := by
            rw [← rotX.sum_comp]
            refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun r _ => ?_
            simp [rotX]
          rw [hrew, ← Fintype.prod_sum (fun r (v : A × A) =>
            A_ (finRotate (n + 1) r) (α (finRotate (n + 1) r)) v.1 v.2 *
            star (C_ r (γ r) v.1 v.2))]
          exact Finset.prod_congr rfl fun r _ => sum_mul_star_eq_trace_conjTranspose_mul _ _
        rw [← Finset.mul_sum, hA_sum, mul_assoc, ← Finset.prod_mul_distrib]
        rfl
    _ = _ := Fintype.sum_prod_type _

/-- **Separated Disk-Overlap Cycle Theorem** for any single separated amplitude `X = ∑ c α • A_α ⊗ B_α`
and every integer replica length `n + 1 ≥ 1`. -/
theorem separated_replica_cycle_expansion
    {A B ι : Type*} [Fintype A] [Fintype B] [DecidableEq A] [Fintype ι]
    (n : ℕ) (c : ι → ℂ) (A_ : ι → Matrix A A ℂ) (B_ : ι → Matrix B B ℂ) :
    let X := separatedAmplitude c A_ B_
    ((physicalTFDGram X) ^ (n + 1)).trace =
      ∑ α : Fin (n + 1) → ι, ∑ γ : Fin (n + 1) → ι,
        (∏ r : Fin (n + 1), c (α r) * star (c (γ r))) *
        ∏ r : Fin (n + 1),
          ((A_ (γ r))ᴴ * A_ (α (finRotate (n + 1) r))).trace *
          ((B_ (γ r))ᴴ * B_ (α r)).trace := by
  dsimp only
  rw [← replicaCycleContraction_eq_physicalTFDGram_pow_trace]
  exact separated_replicaCycleContraction_expansion n (fun _ => c) (fun _ => c)
    (fun _ => A_) (fun _ => A_) (fun _ => B_) (fun _ => B_)

/-- **Two-Time Eight-Overlap Expansion** for `F_22` (two disjoint 2-cycles on separated amplitudes
`X_t` and `X_{t'}` with common interacting normalization `Z_12`). -/
theorem separated_f22_eight_overlap_expansion
    {A B ι₁ ι₂ : Type*} [Fintype A] [Fintype B] [DecidableEq A] [Fintype ι₁] [Fintype ι₂]
    (c₁ : ι₁ → ℂ) (A₁ : ι₁ → Matrix A A ℂ) (B₁ : ι₁ → Matrix B B ℂ)
    (c₂ : ι₂ → ℂ) (A₂ : ι₂ → Matrix A A ℂ) (B₂ : ι₂ → Matrix B B ℂ) (Z₁₂ : ℂ) :
    let X₁ := separatedAmplitude c₁ A₁ B₁
    let X₂ := separatedAmplitude c₂ A₂ B₂
    (((Z₁₂⁻¹) • physicalTFDGram X₁) ^ 2).trace * (((Z₁₂⁻¹) • physicalTFDGram X₂) ^ 2).trace =
      (Z₁₂⁻¹) ^ 4 *
      (∑ α₁ : Fin 2 → ι₁, ∑ γ₁ : Fin 2 → ι₁,
        (∏ r : Fin 2, c₁ (α₁ r) * star (c₁ (γ₁ r))) *
        ∏ r : Fin 2, ((A₁ (γ₁ r))ᴴ * A₁ (α₁ (finRotate 2 r))).trace * ((B₁ (γ₁ r))ᴴ * B₁ (α₁ r)).trace) *
      (∑ α₂ : Fin 2 → ι₂, ∑ γ₂ : Fin 2 → ι₂,
        (∏ r : Fin 2, c₂ (α₂ r) * star (c₂ (γ₂ r))) *
        ∏ r : Fin 2, ((A₂ (γ₂ r))ᴴ * A₂ (α₂ (finRotate 2 r))).trace * ((B₂ (γ₂ r))ᴴ * B₂ (α₂ r)).trace) := by
  dsimp only
  have hsmul (X : Matrix (A × B) (A × B) ℂ) :
      (((Z₁₂⁻¹) • physicalTFDGram X) ^ 2).trace = (Z₁₂⁻¹) ^ 2 * ((physicalTFDGram X) ^ 2).trace := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  rw [hsmul, hsmul, separated_replica_cycle_expansion 1 c₁ A₁ B₁,
    separated_replica_cycle_expansion 1 c₂ A₂ B₂]
  ring

end SeparatedCycle

/-! ### Section 2: Explicit `n = 3` Orientation Witness -/

section OrientationWitness

/-- Three pairwise Hilbert–Schmidt orthonormal `2 × 2` matrices on `Fin 2`. -/
def testA3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 0]

/-- Explicit `n = 3` three-copy orientation witness: on three pure tensor copies
`K r = testA3 r ⊗ₖ 1`, `L r = testA3 (finRotate 3 r) ⊗ₖ 1`, the literal `replicaCycleContraction`
equals the forward `finRotate 3` disk-overlap product (`8`) and is strictly unequal to the
inverse `(finRotate 3).symm` product (`0`), verifying orientation at `n = 3` where `σ ≠ σ⁻¹`. -/
theorem cycle_orientation_n3_witness :
    let K : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun r => Matrix.kroneckerMap (· * ·) (testA3 r) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let L : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun r => Matrix.kroneckerMap (· * ·) (testA3 (finRotate 3 r)) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let forwardProd : ℂ :=
      ∏ r : Fin 3,
        ((testA3 (finRotate 3 r))ᴴ * testA3 (finRotate 3 r)).trace *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace
    let inverseProd : ℂ :=
      ∏ r : Fin 3,
        ((testA3 (finRotate 3 r))ᴴ * testA3 ((finRotate 3).symm r)).trace *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace
    replicaCycleContraction 2 K L = forwardProd ∧
    forwardProd = 8 ∧
    inverseProd = 0 ∧
    forwardProd ≠ inverseProd := by
  dsimp only
  have hK : (fun r => Matrix.kroneckerMap (· * ·) (testA3 r) (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun r => separatedAmplitude (fun _ : Unit => (1 : ℂ)) (fun _ => testA3 r)
        (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext r; simp [separatedAmplitude]
  have hL : (fun r => Matrix.kroneckerMap (· * ·) (testA3 (finRotate 3 r)) (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun r => separatedAmplitude (fun _ : Unit => (1 : ℂ)) (fun _ => testA3 (finRotate 3 r))
        (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext r; simp [separatedAmplitude]
  have heq :
      replicaCycleContraction 2
        (fun r => Matrix.kroneckerMap (· * ·) (testA3 r) (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun r => Matrix.kroneckerMap (· * ·) (testA3 (finRotate 3 r)) (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ∏ r : Fin 3,
        ((testA3 (finRotate 3 r))ᴴ * testA3 (finRotate 3 r)).trace *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
    rw [hK, hL, separated_replicaCycleContraction_expansion]
    simp only [Fintype.sum_unique, star_one, mul_one, Finset.prod_const_one, one_mul]
  have hA_orth : ∀ i j : Fin 3, ((testA3 i)ᴴ * testA3 j).trace = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [testA3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  have h1_tr : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 2 := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hfwd :
      (∏ r : Fin 3,
        ((testA3 (finRotate 3 r))ᴴ * testA3 (finRotate 3 r)).trace *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace) = 8 := by
    simp_rw [hA_orth, h1_tr, ite_true]
    norm_num [Fin.prod_univ_three]
  have hinv :
      (∏ r : Fin 3,
        ((testA3 (finRotate 3 r))ᴴ * testA3 ((finRotate 3).symm r)).trace *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace) = 0 := by
    simp_rw [hA_orth, h1_tr]
    rw [Fin.prod_univ_three]
    simp
  exact ⟨heq, hfwd, hinv, by rw [hfwd, hinv]; norm_num⟩

end OrientationWitness

/-! ### Section 3: General `(n + 1)`-Copy Multilinear Norm Bound and Truncation Error -/

section MultilinearCycle

private theorem hsNorm_physicalVectorizedCut {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) :
    hsNorm (physicalVectorizedCut M) = hsNorm M := by
  have hsq : hsNorm (physicalVectorizedCut M) ^ 2 = hsNorm M ^ 2 := by
    rw [hsNorm_sq, hsNorm_sq]
    let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← e.sum_comp]
    rfl
  nlinarith [hsNorm_nonneg (physicalVectorizedCut M), hsNorm_nonneg M]

private theorem hsNorm_replicaGramChain_le {A B : Type*} [Fintype A] [Fintype B] :
    ∀ (n : ℕ) (K L : Fin (n + 1) → Matrix (A × B) (A × B) ℂ),
      hsNorm (replicaGramChain n K L) ≤ ∏ r : Fin (n + 1), hsNorm (K r) * hsNorm (L r)
  | 0, K, L => by
      dsimp only [replicaGramChain]
      have hprod1 : (∏ r : Fin (0 + 1), hsNorm (K r) * hsNorm (L r)) = hsNorm (K 0) * hsNorm (L 0) :=
        Fin.prod_univ_one (fun r : Fin 1 => hsNorm (K r) * hsNorm (L r))
      rw [hprod1]
      calc hsNorm (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ)
          ≤ hsNorm (physicalVectorizedCut (K 0)) * hsNorm ((physicalVectorizedCut (L 0))ᴴ) :=
            hsNorm_mul_le_hsNorm _ _
        _ = hsNorm (K 0) * hsNorm (L 0) := by
            rw [hsNorm_conjTranspose, hsNorm_physicalVectorizedCut, hsNorm_physicalVectorizedCut]
  | n + 1, K, L => by
      dsimp only [replicaGramChain]
      rw [Fin.prod_univ_succ]
      calc hsNorm ((physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ) *
            replicaGramChain n (fun r => K r.succ) (fun r => L r.succ))
          ≤ hsNorm (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ) *
            hsNorm (replicaGramChain n (fun r => K r.succ) (fun r => L r.succ)) :=
            hsNorm_mul_le_hsNorm _ _
        _ ≤ (hsNorm (K 0) * hsNorm (L 0)) *
            ∏ r : Fin (n + 1), hsNorm (K r.succ) * hsNorm (L r.succ) := by
            refine mul_le_mul ?_ (hsNorm_replicaGramChain_le n _ _)
              (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
            calc hsNorm (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ)
                ≤ hsNorm (physicalVectorizedCut (K 0)) * hsNorm ((physicalVectorizedCut (L 0))ᴴ) :=
                  hsNorm_mul_le_hsNorm _ _
              _ = hsNorm (K 0) * hsNorm (L 0) := by
                  rw [hsNorm_conjTranspose, hsNorm_physicalVectorizedCut, hsNorm_physicalVectorizedCut]

/-- Hilbert–Schmidt contraction bound: for every integer replica length `n + 1 ≥ 1`,
`‖replicaCycleContraction n K L‖ ≤ ∏ r, hsNorm (K r) * hsNorm (L r)`. -/
theorem norm_replicaCycleContraction_le {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (K L : Fin (n + 1) → Matrix (A × B) (A × B) ℂ) :
    ‖replicaCycleContraction n K L‖ ≤ ∏ r : Fin (n + 1), hsNorm (K r) * hsNorm (L r) := by
  rw [replicaCycleContraction_eq_chain_trace]
  cases n with
  | zero =>
      dsimp only [replicaGramChain]
      have hprod1 : (∏ r : Fin (0 + 1), hsNorm (K r) * hsNorm (L r)) = hsNorm (K 0) * hsNorm (L 0) :=
        Fin.prod_univ_one (fun r : Fin 1 => hsNorm (K r) * hsNorm (L r))
      rw [hprod1]
      calc ‖(physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ).trace‖
          ≤ hsNorm (physicalVectorizedCut (K 0)) * hsNorm ((physicalVectorizedCut (L 0))ᴴ) :=
            norm_trace_mul_le_hsNorm _ _
        _ = hsNorm (K 0) * hsNorm (L 0) := by
            rw [hsNorm_conjTranspose, hsNorm_physicalVectorizedCut, hsNorm_physicalVectorizedCut]
  | succ m =>
      dsimp only [replicaGramChain]
      rw [Fin.prod_univ_succ]
      calc ‖((physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ) *
              replicaGramChain m (fun r => K r.succ) (fun r => L r.succ)).trace‖
          ≤ hsNorm (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ) *
            hsNorm (replicaGramChain m (fun r => K r.succ) (fun r => L r.succ)) :=
            norm_trace_mul_le_hsNorm _ _
        _ ≤ (hsNorm (K 0) * hsNorm (L 0)) *
            ∏ r : Fin (m + 1), hsNorm (K r.succ) * hsNorm (L r.succ) := by
            refine mul_le_mul ?_ (hsNorm_replicaGramChain_le m _ _)
              (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
            calc hsNorm (physicalVectorizedCut (K 0) * (physicalVectorizedCut (L 0))ᴴ)
                ≤ hsNorm (physicalVectorizedCut (K 0)) * hsNorm ((physicalVectorizedCut (L 0))ᴴ) :=
                  hsNorm_mul_le_hsNorm _ _
              _ = hsNorm (K 0) * hsNorm (L 0) := by
                  rw [hsNorm_conjTranspose, hsNorm_physicalVectorizedCut, hsNorm_physicalVectorizedCut]

/-- Even/odd slot projection for `2 * (n + 1)` complex-linear arguments: even slot `2 * r` is
ket `K r` and odd slot `2 * r + 1` is entrywise-conjugated bra `matrixEntryConj (L r)`. -/
def cycleEvenSlot {n : ℕ} (r : Fin (n + 1)) : Fin (2 * (n + 1)) :=
  ⟨2 * r.val, by omega⟩

def cycleOddSlot {n : ℕ} (r : Fin (n + 1)) : Fin (2 * (n + 1)) :=
  ⟨2 * r.val + 1, by omega⟩

/-- General `2 * (n + 1)`-linear continuous contraction map on HS vectors with operator norm `≤ 1`,
whose value on `![K_0, K_0*, ..., K_n, K_n*]` is `replicaCycleContraction n K L`. -/
def replicaCycleMultilinear {A B : Type*} [Fintype A] [Fintype B] (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (2 * (n + 1)) => EuclideanSpace ℂ ((A × B) × (A × B))) ℂ :=
  let toFun : (Fin (2 * (n + 1)) → EuclideanSpace ℂ ((A × B) × (A × B))) → ℂ := fun v =>
    replicaCycleContraction n
      (fun r => ofHsVec (v (cycleEvenSlot r)))
      (fun r => matrixEntryConj (ofHsVec (v (cycleOddSlot r))))
  let evalAt (v : Fin (2 * (n + 1)) → EuclideanSpace ℂ ((A × B) × (A × B))) : ℂ :=
    ∑ x : Fin (n + 1) → A × A, ∑ y : Fin (n + 1) → B × B,
      ∏ r : Fin (n + 1),
        v (cycleEvenSlot r) (((x r).1, (y r).1), ((x r).2, (y r).2)) *
        v (cycleOddSlot r) (((x (finRotate (n + 1) r)).1, (y r).1),
                            ((x (finRotate (n + 1) r)).2, (y r).2))
  have htoFun_eq : ∀ v, toFun v = evalAt v := by
    intro v
    unfold toFun evalAt replicaCycleContraction ofHsVec matrixEntryConj
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.prod_congr rfl fun r _ => by simp
  have hnorm_v : ∀ v, ‖toFun v‖ ≤ 1 * ∏ i : Fin (2 * (n + 1)), ‖v i‖ := by
    intro v
    rw [one_mul]
    have hbd := norm_replicaCycleContraction_le n
      (fun r => ofHsVec (v (cycleEvenSlot r)))
      (fun r => matrixEntryConj (ofHsVec (v (cycleOddSlot r))))
    have hhs_of : ∀ u : EuclideanSpace ℂ ((A × B) × (A × B)), hsNorm (ofHsVec u) = ‖u‖ := by
      intro u
      have hsq : hsNorm (ofHsVec u) ^ 2 = ‖u‖ ^ 2 := by
        rw [hsNorm_sq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type (f := fun p : (A × B) × (A × B) => ‖u.ofLp p‖ ^ 2)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Complex.normSq_eq_norm_sq]; rfl
      nlinarith [hsNorm_nonneg (ofHsVec u), norm_nonneg u]
    have hhs_conj : ∀ M : Matrix (A × B) (A × B) ℂ, hsNorm (matrixEntryConj M) = hsNorm M := by
      intro M
      have hsq : hsNorm (matrixEntryConj M) ^ 2 = hsNorm M ^ 2 := by
        rw [hsNorm_sq, hsNorm_sq]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp [matrixEntryConj]
      nlinarith [hsNorm_nonneg (matrixEntryConj M), hsNorm_nonneg M]
    have hprod_eq :
        (∏ r : Fin (n + 1), ‖v (cycleEvenSlot r)‖ * ‖v (cycleOddSlot r)‖) =
          ∏ i : Fin (2 * (n + 1)), ‖v i‖ := by
      let e : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
          left_inv := fun ⟨⟨r, hr⟩, ⟨b, hb⟩⟩ => by ext <;> dsimp <;> omega
          right_inv := fun ⟨i, hi⟩ => by ext; dsimp; omega }
      rw [← e.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_two]
      rfl
    calc ‖toFun v‖
        ≤ ∏ r : Fin (n + 1),
            hsNorm (ofHsVec (v (cycleEvenSlot r))) *
            hsNorm (matrixEntryConj (ofHsVec (v (cycleOddSlot r)))) := hbd
      _ = ∏ r : Fin (n + 1), ‖v (cycleEvenSlot r)‖ * ‖v (cycleOddSlot r)‖ := by
            simp_rw [hhs_conj, hhs_of]
      _ = ∏ i : Fin (2 * (n + 1)), ‖v i‖ := hprod_eq
  MultilinearMap.mkContinuous
    { toFun := toFun
      map_update_add' := fun v i a b => by
        classical
        simp only [htoFun_eq, evalAt]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        let r₀ : Fin (n + 1) := ⟨i.val / 2, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
        have hrest : ∀ (w : EuclideanSpace ℂ ((A × B) × (A × B))),
            (∏ r ∈ Finset.univ.erase r₀,
              Function.update v i w (cycleEvenSlot r) (((x r).1, (y r).1), ((x r).2, (y r).2)) *
              Function.update v i w (cycleOddSlot r)
                (((x (finRotate (n + 1) r)).1, (y r).1), ((x (finRotate (n + 1) r)).2, (y r).2))) =
            (∏ r ∈ Finset.univ.erase r₀,
              v (cycleEvenSlot r) (((x r).1, (y r).1), ((x r).2, (y r).2)) *
              v (cycleOddSlot r)
                (((x (finRotate (n + 1) r)).1, (y r).1), ((x (finRotate (n + 1) r)).2, (y r).2))) := by
          intro w
          refine Finset.prod_congr rfl fun r hr => ?_
          have hrne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have he : cycleEvenSlot r ≠ i := fun h => hrne (Fin.ext (by
            have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this ⊢; omega))
          have ho : cycleOddSlot r ≠ i := fun h => hrne (Fin.ext (by
            have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this ⊢; omega))
          simp [Function.update_of_ne he, Function.update_of_ne ho]
        rw [hrest (a + b), hrest a, hrest b, ← add_mul]
        congr 1
        by_cases hpar : i.val % 2 = 0
        · have he : cycleEvenSlot r₀ = i := Fin.ext (by simp [cycleEvenSlot, r₀]; omega)
          have ho : cycleOddSlot r₀ ≠ i := fun h => by
            have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this; omega
          rw [he, Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne ho, Function.update_of_ne ho, Function.update_of_ne ho]
          exact add_mul _ _ _
        · have ho : cycleOddSlot r₀ = i := Fin.ext (by simp [cycleOddSlot, r₀]; omega)
          have he : cycleEvenSlot r₀ ≠ i := fun h => by
            have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this; omega
          rw [ho, Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne he, Function.update_of_ne he, Function.update_of_ne he]
          exact mul_add _ _ _
      map_update_smul' := fun v i c a => by
        classical
        simp only [htoFun_eq, evalAt, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        let r₀ : Fin (n + 1) := ⟨i.val / 2, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
        have hrest : ∀ (w : EuclideanSpace ℂ ((A × B) × (A × B))),
            (∏ r ∈ Finset.univ.erase r₀,
              Function.update v i w (cycleEvenSlot r) (((x r).1, (y r).1), ((x r).2, (y r).2)) *
              Function.update v i w (cycleOddSlot r)
                (((x (finRotate (n + 1) r)).1, (y r).1), ((x (finRotate (n + 1) r)).2, (y r).2))) =
            (∏ r ∈ Finset.univ.erase r₀,
              v (cycleEvenSlot r) (((x r).1, (y r).1), ((x r).2, (y r).2)) *
              v (cycleOddSlot r)
                (((x (finRotate (n + 1) r)).1, (y r).1), ((x (finRotate (n + 1) r)).2, (y r).2))) := by
          intro w
          refine Finset.prod_congr rfl fun r hr => ?_
          have hrne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have he : cycleEvenSlot r ≠ i := fun h => hrne (Fin.ext (by
            have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this ⊢; omega))
          have ho : cycleOddSlot r ≠ i := fun h => hrne (Fin.ext (by
            have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this ⊢; omega))
          simp [Function.update_of_ne he, Function.update_of_ne ho]
        rw [hrest (c • a), hrest a, ← mul_assoc]
        congr 1
        by_cases hpar : i.val % 2 = 0
        · have he : cycleEvenSlot r₀ = i := Fin.ext (by simp [cycleEvenSlot, r₀]; omega)
          have ho : cycleOddSlot r₀ ≠ i := fun h => by
            have := congrArg Fin.val h; simp [cycleOddSlot, r₀] at this; omega
          rw [he, Function.update_self, Function.update_self,
            Function.update_of_ne ho, Function.update_of_ne ho]
          exact mul_assoc _ _ _
        · have ho : cycleOddSlot r₀ = i := Fin.ext (by simp [cycleOddSlot, r₀]; omega)
          have he : cycleEvenSlot r₀ ≠ i := fun h => by
            have := congrArg Fin.val h; simp [cycleEvenSlot, r₀] at this; omega
          rw [ho, Function.update_self, Function.update_self,
            Function.update_of_ne he, Function.update_of_ne he]
          exact mul_left_comm _ _ _ }
    1 hnorm_v

/-- Operator norm bound `‖replicaCycleMultilinear n‖ ≤ 1` for every `n : ℕ`. -/
theorem norm_replicaCycleMultilinear_le_one {A B : Type*} [Fintype A] [Fintype B] (n : ℕ) :
    ‖replicaCycleMultilinear (A := A) (B := B) n‖ ≤ 1 := by
  unfold replicaCycleMultilinear
  exact MultilinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Alternating ket/bra vector for `n + 1` copies of an amplitude `M`. -/
def cycleAltArgs {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    (M : Matrix (A × B) (A × B) ℂ) : Fin (2 * (n + 1)) → EuclideanSpace ℂ ((A × B) × (A × B)) :=
  fun i => if i.val % 2 = 0 then hsVec M else hsVec (matrixEntryConj M)

/-- Evaluating `replicaCycleMultilinear n` on `cycleAltArgs n M` yields
`((physicalTFDGram M) ^ (n + 1)).trace`. -/
theorem replicaCycleMultilinear_cycleAltArgs {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (n : ℕ) (M : Matrix (A × B) (A × B) ℂ) :
    replicaCycleMultilinear n (cycleAltArgs n M) = ((physicalTFDGram M) ^ (n + 1)).trace := by
  have heven (r : Fin (n + 1)) : ofHsVec (cycleAltArgs n M (cycleEvenSlot r)) = M := by
    simp [cycleAltArgs, cycleEvenSlot]; rfl
  have hodd (r : Fin (n + 1)) :
      matrixEntryConj (ofHsVec (cycleAltArgs n M (cycleOddSlot r))) = M := by
    have hp : (2 * r.val + 1) % 2 ≠ 0 := by omega
    simp only [cycleAltArgs, cycleOddSlot, hp, ↓reduceIte]
    ext p q; simp [ofHsVec, hsVec, matrixEntryConj]
  change replicaCycleContraction n _ _ = _
  simp_rw [heven, hodd]
  exact replicaCycleContraction_eq_physicalTFDGram_pow_trace n M

/-- **General Integer-Replica Truncation Bound**: for any normalized amplitude `K` (`0 < Z₁₂`),
any truncated amplitude `K_trunc` with `hsNorm (K_trunc - K) / √Z₁₂ ≤ ε`, and EVERY `n : ℕ`:
`‖(Z₁₂⁻¹)^(n+1) * Tr((physicalTFDGram K_trunc)^(n+1)) - Tr(ρ_A^(n+1))‖ ≤ (1 + ε)^(2*(n+1)) - 1`. -/
theorem replicaCycle_truncation_error
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (n : ℕ) (K K_trunc : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : hsNorm (K_trunc - K) / Real.sqrt (physicalTFDNormSq K) ≤ ε) :
    let Z₁₂ := physicalTFDNormSq K
    let ρ_A := physicalTFDReducedDensity K hK
    ‖((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram K_trunc) ^ (n + 1)).trace -
        ((ρ_A.matrix) ^ (n + 1)).trace‖ ≤
      (1 + ε) ^ (2 * (n + 1)) - 1 := by
  dsimp only
  set Z₁₂ := physicalTFDNormSq K
  set sZ := Real.sqrt Z₁₂
  have hsZ_pos : 0 < sZ := Real.sqrt_pos.mpr hK
  set nK : Matrix (A × B) (A × B) ℂ := (sZ⁻¹ : ℝ) • K
  set nKt : Matrix (A × B) (A × B) ℂ := (sZ⁻¹ : ℝ) • K_trunc
  have hnorm_hsVec (M : Matrix (A × B) (A × B) ℂ) : ‖hsVec M‖ = hsNorm M := by
    have hsq : ‖hsVec M‖ ^ 2 = hsNorm M ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsNorm_sq,
        Fintype.sum_prod_type (f := fun p : (A × B) × (A × B) => ‖(hsVec M).ofLp p‖ ^ 2)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.normSq_eq_norm_sq]; rfl
    nlinarith [norm_nonneg (hsVec M), hsNorm_nonneg M]
  have hhs_conj (M : Matrix (A × B) (A × B) ℂ) : hsNorm (matrixEntryConj M) = hsNorm M := by
    have hsq : hsNorm (matrixEntryConj M) ^ 2 = hsNorm M ^ 2 := by
      rw [hsNorm_sq, hsNorm_sq]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp [matrixEntryConj]
    nlinarith [hsNorm_nonneg (matrixEntryConj M), hsNorm_nonneg M]
  have hhs_rsmul (c : ℝ) (M : Matrix (A × B) (A × B) ℂ) : hsNorm (c • M) = |c| * hsNorm M := by
    have h := hsNorm_smul (c : ℂ) M
    have heq : (c : ℂ) • M = c • M := by
      ext i j; simp [Complex.real_smul]
    rw [heq, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hnK_norm : hsNorm nK = 1 := by
    rw [hhs_rsmul sZ⁻¹ K, abs_of_pos (inv_pos.mpr hsZ_pos), hsNorm_eq_sqrt_physicalTFDNormSq]
    exact inv_mul_cancel₀ hsZ_pos.ne'
  have ha : ∀ i : Fin (2 * (n + 1)), ‖cycleAltArgs n nK i‖ ≤ 1 := by
    intro i
    unfold cycleAltArgs
    split_ifs <;> rw [hnorm_hsVec]
    · exact hnK_norm.le
    · rw [hhs_conj]; exact hnK_norm.le
  have hstep_diff : ∀ i : Fin (2 * (n + 1)),
      ‖cycleAltArgs n nKt i - cycleAltArgs n nK i‖ ≤ ε := by
    intro i
    have hsub_hs : hsNorm (nKt - nK) ≤ ε := by
      have h1 : nKt - nK = (sZ⁻¹ : ℝ) • (K_trunc - K) := by
        simp [nKt, nK, smul_sub]
      rw [h1, hhs_rsmul sZ⁻¹ (K_trunc - K), abs_of_pos (inv_pos.mpr hsZ_pos), inv_mul_eq_div]
      exact hdiff
    unfold cycleAltArgs
    split_ifs
    · have hlin : hsVec nKt - hsVec nK = hsVec (nKt - nK) := rfl
      rw [hlin, hnorm_hsVec]; exact hsub_hs
    · have hlin : hsVec (matrixEntryConj nKt) - hsVec (matrixEntryConj nK) =
          hsVec (matrixEntryConj (nKt - nK)) := by
        ext ⟨p, q⟩; simp [hsVec, matrixEntryConj]
      rw [hlin, hnorm_hsVec, hhs_conj]; exact hsub_hs
  have hgram_smul (M : Matrix (A × B) (A × B) ℂ) :
      physicalTFDGram ((sZ⁻¹ : ℝ) • M) = ((Z₁₂ : ℂ)⁻¹) • physicalTFDGram M := by
    ext u v
    simp only [physicalTFDGram, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq : ((sZ⁻¹ : ℝ) : ℂ) * ((sZ⁻¹ : ℝ) : ℂ) = ((Z₁₂ : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hK.le, Complex.ofReal_inv]
    calc ((sZ⁻¹ : ℝ) : ℂ) * M (u.1, y.1) (u.2, y.2) *
          (((sZ⁻¹ : ℝ) : ℂ) * star (M (v.1, y.1) (v.2, y.2)))
        = (((sZ⁻¹ : ℝ) : ℂ) * ((sZ⁻¹ : ℝ) : ℂ)) *
            (M (u.1, y.1) (u.2, y.2) * star (M (v.1, y.1) (v.2, y.2))) := by ring
      _ = ((Z₁₂ : ℂ)⁻¹) * (M (u.1, y.1) (u.2, y.2) * star (M (v.1, y.1) (v.2, y.2))) := by
            rw [hsq]
  have hKt_val : replicaCycleMultilinear n (cycleAltArgs n nKt) =
      ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram K_trunc) ^ (n + 1)).trace := by
    rw [replicaCycleMultilinear_cycleAltArgs, hgram_smul, smul_pow, Matrix.trace_smul, smul_eq_mul]
  have hK_val : replicaCycleMultilinear n (cycleAltArgs n nK) =
      ((physicalTFDReducedDensity K hK).matrix ^ (n + 1)).trace := by
    rw [replicaCycleMultilinear_cycleAltArgs, hgram_smul]
    have hρ : (physicalTFDReducedDensity K hK).matrix = ((Z₁₂ : ℂ)⁻¹) • physicalTFDGram K := by
      have hgram := jt_tfd_physical_gram_realignment K hK
      have hcut : physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ = physicalTFDGram K := by
        ext u v; simp [Matrix.mul_apply, physicalVectorizedCut, Matrix.conjTranspose_apply,
          physicalTFDGram]
      rw [hcut] at hgram
      have h1 : (Z₁₂⁻¹ : ℝ) • (Z₁₂ • (physicalTFDReducedDensity K hK).matrix) =
          (Z₁₂⁻¹ : ℝ) • physicalTFDGram K := congrArg ((Z₁₂⁻¹ : ℝ) • ·) hgram
      rw [smul_smul, inv_mul_cancel₀ hK.ne', one_smul] at h1
      rw [h1]
      ext u v; simp [Complex.real_smul, Complex.ofReal_inv]
    rw [hρ]
  have herr := jt_tfd_dyson_cap_and_f22_error (2 * (n + 1))
    (replicaCycleMultilinear (A := A) (B := B) n) (cycleAltArgs n nK) (cycleAltArgs n nKt)
    ε hε ha hstep_diff
  rw [hKt_val, hK_val] at herr
  have hpow_nonneg : 0 ≤ (1 + ε) ^ (2 * (n + 1)) - 1 := by
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ (2 * (n + 1)) := one_le_pow₀ (by linarith)
    linarith
  exact herr.trans (mul_le_of_le_one_left hpow_nonneg (norm_replicaCycleMultilinear_le_one n))

end MultilinearCycle

/-! ### Section 4: Ordinary Hilbert Swap vs. Bare Graded Swap Contrast -/

section SwapContrast

/-- Concrete `2 × 2` matrix contrast between ordinary trace `Tr(ρ^2)` and parity-weighted
supertrace `Tr(Γ * ρ^2)` for even (`Γ`-commuting) states under the diagonal `±1` grading
`Γ = grade ![false, true]`: on the pure odd-sector state `ρ_odd`, `Tr(ρ_odd^2) = 1 ≠ -1 = Tr(Γ * ρ_odd^2)`,
and on the balanced even/odd state `ρ_mix`, `Tr(ρ_mix^2) = 1/2 ≠ 0 = Tr(Γ * ρ_mix^2)`. -/
theorem ordinary_vs_graded_swap_contrast :
    let Γ : Matrix (Fin 2) (Fin 2) ℂ := GradedTfdInteraction.grade (![false, true] : Fin 2 → Bool)
    let ρ_odd : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let ρ_mix : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]
    Γ * ρ_odd = ρ_odd * Γ ∧
    Γ * ρ_mix = ρ_mix * Γ ∧
    (ρ_odd ^ 2).trace = 1 ∧ (Γ * ρ_odd ^ 2).trace = -1 ∧ (ρ_odd ^ 2).trace ≠ (Γ * ρ_odd ^ 2).trace ∧
    (ρ_mix ^ 2).trace = (1 / 2 : ℂ) ∧ (Γ * ρ_mix ^ 2).trace = 0 ∧
      (ρ_mix ^ 2).trace ≠ (Γ * ρ_mix ^ 2).trace := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [GradedTfdInteraction.grade, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [GradedTfdInteraction.grade, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · simp [sq, GradedTfdInteraction.grade, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [sq, GradedTfdInteraction.grade, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num
  · simp [sq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  · simp [sq, GradedTfdInteraction.grade, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [sq, GradedTfdInteraction.grade, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two]

end SwapContrast

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
