import SixBirdsBH.Replica.Gravitational.WallCoarseSelection
import SixBirdsBH.Replica.Gravitational.BohrBeyPotential
import SixBirdsBH.Replica.SynchronizedScanColourRec

/-!
# Native Connected Cumulants, Three-Color Coercivity, Individual Cactus Control, and Head-Uniform Inverse

This module develops the native analytic layer for the full old/new conditioning chart:

1. **Block-Wick calculus and three-color coercivity:** Using `SynchronizedScanColourRec` and
   `synchronized_trace_positive`, we construct the monic `q`-Hermite and one-`B` Wick blocks in
   `SynchronizedAlgebra`, prove the exact `B`-chord contraction laws (`B H_k B ↦ r^k H_k` and
   `B W_{m,n} B ↦ ρ r^{m+n} W_{m,n}`), identify the exact orthogonal one-`B` projection and its
   9-pairing cancellation, and derive uniform `L²` coercivity of the native cubic response via the
   three-distinct-color Schur-product bound `K ≥ (1 - ρ)^3 I` without braid representations.
2. **Connected `B`-chord cumulants and analytic `Q`-densities.**
3. **Individual `RootedCactus` weak errors (`H^{-37}`), connected-pinch `J_0 d_{0,j}^2` bound,
   and square-root edge absorption.**
4. **Conditional projected Gram (14a), four-term `T_{full,θ}`, softened-weight head-uniform
   mixed-`H^s` inverse, and `O(θ)` perturbation.**
-/

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory Filter Polynomial Polynomial.Chebyshev
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational
open BohrBeyEquilibrium WallCoarse WallFactory SourceLimit
open scoped BigOperators Matrix NNReal Topology RealInnerProductSpace MonoidAlgebra

namespace SixBirdsBH.Replica.Gravitational.WallChart

/-! ## Section 1: Synchronized Wick Block Algebra and Three-Color Coercivity -/

/-- Two-color crossing matrix for `(A, B)` with `q_{AA} = q`, `q_{AB} = q^2`, `q_{BB} = q^4`. -/
def nativeQ (q : ℝ) : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => q
  | ⟨0, _⟩, ⟨1, _⟩ => q ^ 2
  | ⟨1, _⟩, ⟨0, _⟩ => q ^ 2
  | ⟨1, _⟩, ⟨1, _⟩ => q ^ 4

theorem nativeQ_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : Fin 2) :
    nativeQ q i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq4 : q ^ 4 ≤ 1 := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg q]
  fin_cases i <;> fin_cases j <;> simp only [nativeQ, Set.mem_Icc]
  · exact ⟨hq0, hq1⟩
  · exact ⟨sq_nonneg q, hq2⟩
  · exact ⟨sq_nonneg q, hq2⟩
  · exact ⟨by positivity, hq4⟩

theorem nativeQ_symm (q : ℝ) (i j : Fin 2) : nativeQ q i j = nativeQ q j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Four-color crossing matrix for `(A, B_1, B_2, B_3)` with `q_{AA} = q`, `q_{A B_i} = q^2`,
and mutual matter crossing weight `1`. -/
def threeColorQ (q : ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => q
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => q ^ 2
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => q ^ 2
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => 1

theorem threeColorQ_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : Fin 4) :
    threeColorQ q i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  fin_cases i <;> fin_cases j <;> simp only [threeColorQ, Set.mem_Icc] <;>
    first | exact ⟨hq0, hq1⟩ | exact ⟨sq_nonneg q, hq2⟩ | exact ⟨zero_le_one, le_rfl⟩

theorem threeColorQ_symm (q : ℝ) (i j : Fin 4) : threeColorQ q i j = threeColorQ q j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Four-color crossing matrix for `(A, B_T, B_L, B_R)` keeping original crossing weights
`q_{AA} = q`, `q_{A B_*} = q^2`, `q_{B_* B_*} = q^4` while distinguishing the three `B`-pair roles. -/
def splitColorQ (q : ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => q
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => q ^ 2
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => q ^ 2
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => q ^ 4

theorem splitColorQ_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : Fin 4) :
    splitColorQ q i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq4 : q ^ 4 ≤ 1 := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg q]
  fin_cases i <;> fin_cases j <;> simp only [splitColorQ, Set.mem_Icc] <;>
    first | exact ⟨hq0, hq1⟩ | exact ⟨sq_nonneg q, hq2⟩ | exact ⟨by positivity, hq4⟩

theorem splitColorQ_symm (q : ℝ) (i j : Fin 4) : splitColorQ q i j = splitColorQ q j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The `q`-integer `[n]_q = ∑_{j < n} q^j`. -/
def qInt (q : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, q ^ j

theorem qInt_zero (q : ℝ) : qInt q 0 = 0 := by simp [qInt]

theorem qInt_one (q : ℝ) : qInt q 1 = 1 := by simp [qInt]

theorem qInt_succ (q : ℝ) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  simp [qInt, Finset.sum_range_succ]

theorem qInt_pos {q : ℝ} (hq0 : 0 ≤ q) {n : ℕ} (hn : 0 < n) : 0 < qInt q n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold qInt
    rw [Finset.sum_range_succ']
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, q ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _
    linarith [pow_zero q]

theorem qInt_mul_one_sub (q : ℝ) (n : ℕ) : qInt q n * (1 - q) = 1 - q ^ n := by
  induction n with
  | zero => simp [qInt]
  | succ m ih =>
    rw [qInt_succ, add_mul, ih]
    ring

/-- The `q`-factorial `[n]_q! = ∏_{j = 1}^n [j]_q`. -/
def qFact (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => qInt q (n + 1) * qFact q n

theorem qFact_pos {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) : 0 < qFact q n := by
  induction n with
  | zero => simp [qFact]
  | succ m ih => exact mul_pos (qInt_pos hq0 (Nat.succ_pos m)) ih

theorem qFact_mul_one_sub_pow (q : ℝ) (n : ℕ) :
    qFact q n * (1 - q) ^ n = canonicalQPochhammerPrefix q n := by
  induction n with
  | zero => simp [qFact, canonicalQPochhammerPrefix]
  | succ m ih =>
    rw [qFact, pow_succ, show qInt q (m + 1) * qFact q m * ((1 - q) ^ m * (1 - q)) =
        (qInt q (m + 1) * (1 - q)) * (qFact q m * (1 - q) ^ m) by ring,
      qInt_mul_one_sub, ih]
    unfold canonicalQPochhammerPrefix
    rw [Finset.prod_range_succ]
    ring

/-- Generator `A = ι 0` in `SynchronizedAlgebra c` (for `c > 0`). -/
abbrev genA {c : ℕ} [NeZero c] : SynchronizedAlgebra c :=
  FreeAlgebra.ι ℝ (0 : Fin c)

/-- Monic `q`-Hermite polynomial evaluated at `genA` in `SynchronizedAlgebra c`. -/
def qHermiteAlg {c : ℕ} [NeZero c] (q : ℝ) : ℕ → SynchronizedAlgebra c
  | 0 => 1
  | 1 => genA
  | n + 2 => qHermiteAlg q (n + 1) * genA - qInt q (n + 1) • qHermiteAlg q n

theorem star_qHermiteAlg {c : ℕ} [NeZero c] (q : ℝ) :
    ∀ n : ℕ, star (qHermiteAlg (c := c) q n) = qHermiteAlg (c := c) q n
  | 0 => by simp [qHermiteAlg]
  | 1 => by simp [qHermiteAlg, genA]
  | n + 2 => by
    -- `qHermiteAlg q k` is a polynomial in `genA`, hence commutes with `genA`
    have hcomm : ∀ k : ℕ, qHermiteAlg (c := c) q k * genA = genA * qHermiteAlg (c := c) q k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [qHermiteAlg]
        | 1 => simp [qHermiteAlg]
        | m + 2 =>
          simp only [qHermiteAlg, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
          rw [← mul_assoc (qHermiteAlg q (m + 1)) genA genA, ih (m + 1) (by omega),
            ih m (by omega), mul_assoc, ih (m + 1) (by omega)]
    simp only [qHermiteAlg, star_sub, StarMul.star_mul, FreeAlgebra.star_ι]
    rw [Algebra.smul_def, StarMul.star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes,
      star_qHermiteAlg (c := c) q (n + 1), star_qHermiteAlg (c := c) q n,
      hcomm (n + 1), ← Algebra.smul_def]

/-- Monic `q`-Hermite polynomial as a genuine univariate polynomial in `ℝ[X]`. -/
def qHermitePoly (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * qHermitePoly q (n + 1) - Polynomial.C (qInt q (n + 1)) * qHermitePoly q n

theorem qHermitePoly_degree_le (q : ℝ) : ∀ n : ℕ, (qHermitePoly q n).natDegree ≤ n
  | 0 => by simp [qHermitePoly]
  | 1 => by simp [qHermitePoly]
  | n + 2 => by
    simp only [qHermitePoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by
        have ih := qHermitePoly_degree_le q (n + 1)
        simp only [Polynomial.natDegree_X]; omega)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by
        have ih := qHermitePoly_degree_le q n; omega)

/-- The one-`B` Wick-ordered polynomial `W_{m,n}(A, B_col)` in `SynchronizedAlgebra c`, where
`col : Fin c` is a nonzero matter color (`col ≠ 0`) with `Q 0 0 = q` and `Q 0 col = q^2`. -/
def wick1BAlg {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c) : ℕ → ℕ → SynchronizedAlgebra c
  | m, 0 => qHermiteAlg q m * FreeAlgebra.ι ℝ col
  | 0, 1 => wick1BAlg q col 0 0 * genA
  | m + 1, 1 =>
      wick1BAlg q col (m + 1) 0 * genA - (q ^ 2 * qInt q (m + 1)) • wick1BAlg q col m 0
  | 0, n + 2 =>
      wick1BAlg q col 0 (n + 1) * genA - qInt q (n + 1) • wick1BAlg q col 0 n
  | m + 1, n + 2 =>
      wick1BAlg q col (m + 1) (n + 1) * genA
        - qInt q (n + 1) • wick1BAlg q col (m + 1) n
        - (q ^ (n + 1) * q ^ 2 * qInt q (m + 1)) • wick1BAlg q col m (n + 1)

/-- Linear functional evaluating `replicaWickColourRec Q pending (w ++ xs)` on a free-algebra
element `p`, representing the `q`-Fock state after feeding `p` into `pending` followed by suffix `xs`. -/
def wickFockEval {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending : List (Fin c)) (xs : List (Fin c)) :
    SynchronizedAlgebra c →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun w : FreeMonoid (Fin c) =>
    replicaWickColourRec Q pending (FreeMonoid.toList w ++ xs))).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

theorem wickFockEval_word {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending xs w : List (Fin c)) :
    wickFockEval Q pending xs (synchronizedPolynomialWord w) =
      replicaWickColourRec Q pending (w ++ xs) := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have he : synchronizedPolynomialWord w = e.symm (MonoidAlgebra.single (FreeMonoid.ofList w) 1) := by
    change synchronizedPolynomialWord w = MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _
      (FreeMonoid.lift (FreeAlgebra.ι ℝ)) (MonoidAlgebra.single (FreeMonoid.ofList w) 1)
    rw [MonoidAlgebra.lift_single, FreeMonoid.lift_ofList, one_smul]; rfl
  rw [he]
  change Finsupp.linearCombination ℝ (fun v : FreeMonoid (Fin c) =>
    replicaWickColourRec Q pending (FreeMonoid.toList v ++ xs))
      (e (e.symm (MonoidAlgebra.single (FreeMonoid.ofList w) 1))) = _
  rw [e.apply_symm_apply, Finsupp.linearCombination_single, one_smul, FreeMonoid.toList_ofList]

theorem wickFockEval_one {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending xs : List (Fin c)) :
    wickFockEval Q pending xs 1 = replicaWickColourRec Q pending xs := by
  simpa [synchronizedPolynomialWord] using wickFockEval_word Q pending xs []

theorem wickFockEval_ι {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending xs : List (Fin c)) (a : Fin c) :
    wickFockEval Q pending xs (FreeAlgebra.ι ℝ a) = replicaWickColourRec Q pending (a :: xs) := by
  simpa [synchronizedPolynomialWord] using wickFockEval_word Q pending xs [a]

theorem wickFockEval_mul_ι {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending xs : List (Fin c))
    (p : SynchronizedAlgebra c) (a : Fin c) :
    wickFockEval Q pending xs (p * FreeAlgebra.ι ℝ a) = wickFockEval Q pending (a :: xs) p := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, add_mul, hf, hg]
  | single w r =>
    have hw : e.symm (MonoidAlgebra.single w r) = r • synchronizedPolynomialWord (FreeMonoid.toList w) := by
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single w r) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]; rfl
    rw [hw, smul_mul_assoc, map_smul, map_smul]; congr 1
    have hmul : synchronizedPolynomialWord (FreeMonoid.toList w) * FreeAlgebra.ι ℝ a =
        synchronizedPolynomialWord (FreeMonoid.toList w ++ [a]) := by
      simp [synchronizedPolynomialWord, List.map_append, List.prod_append]
    rw [hmul, wickFockEval_word, wickFockEval_word, List.append_assoc, List.singleton_append]

theorem wickFockEval_mul_word {c : ℕ} (Q : Fin c → Fin c → ℝ) (pending xs w : List (Fin c))
    (p : SynchronizedAlgebra c) :
    wickFockEval Q pending xs (p * synchronizedPolynomialWord w) =
      wickFockEval Q pending (w ++ xs) p := by
  induction w generalizing xs p with
  | nil => simp [synchronizedPolynomialWord]
  | cons a w ih =>
    have hcons : synchronizedPolynomialWord (a :: w) =
        FreeAlgebra.ι ℝ a * synchronizedPolynomialWord w := by
      simp [synchronizedPolynomialWord]
    rw [hcons, ← mul_assoc, ih, wickFockEval_mul_ι]; simp

theorem wickFockEval_ι_mul {c : ℕ} (Q : Fin c → Fin c → ℝ) (a : Fin c) (xs : List (Fin c))
    (p : SynchronizedAlgebra c) :
    wickFockEval Q [] xs (FreeAlgebra.ι ℝ a * p) = wickFockEval Q [a] xs p := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | single w r =>
    have hw : e.symm (MonoidAlgebra.single w r) = r • synchronizedPolynomialWord (FreeMonoid.toList w) := by
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single w r) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]; rfl
    rw [hw, mul_smul_comm, map_smul, map_smul]; congr 1
    have hmul : FreeAlgebra.ι ℝ a * synchronizedPolynomialWord (FreeMonoid.toList w) =
        synchronizedPolynomialWord (a :: FreeMonoid.toList w) := by
      simp [synchronizedPolynomialWord]
    rw [hmul, wickFockEval_word, wickFockEval_word, List.cons_append, replicaWickColourRec]; simp

/-- `wickFockEval Q [] [] p` equals `synchronizedTrace Q p` for every polynomial `p`. -/
theorem wickFockEval_nil_eq_synchronizedTrace {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (p : SynchronizedAlgebra c) :
    wickFockEval Q [] [] p = synchronizedTrace Q p := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single w r =>
    have hw : e.symm (MonoidAlgebra.single w r) = r • synchronizedPolynomialWord (FreeMonoid.toList w) := by
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single w r) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]; rfl
    rw [hw, map_smul, map_smul]; congr 1
    rw [wickFockEval_word, List.append_nil, synchronized_trace_word]
    have hscan := replica_scan_moment_eq_colour_rec Q (FreeMonoid.toList w).get []
      (List.finRange (FreeMonoid.toList w).length) (by simp) (replica_finRange_pairwise_lt _) (by simp)
    have hopen := replica_opening_sum_eq_scan Q (FreeMonoid.toList w).get
      (List.finRange (FreeMonoid.toList w).length) (replica_finRange_pairwise_lt _)
    have hmap : (List.finRange (FreeMonoid.toList w).length).map (FreeMonoid.toList w).get =
        FreeMonoid.toList w := by
      rw [← List.ofFn_eq_map, List.ofFn_get]
    rw [List.map_nil, hmap] at hscan
    rw [← hscan, ← hopen]
    unfold synchronizedMixedMoment
    congr 1
    have hterm : ∀ (l : List (List (Fin (FreeMonoid.toList w).length × Fin (FreeMonoid.toList w).length))),
        (hl : ∀ x ∈ l, x ∈ replicaPairings (List.finRange (FreeMonoid.toList w).length)) →
        l.map (replicaPairingColourWeight Q (FreeMonoid.toList w).get) =
        l.attach.map (fun x =>
          if synchronizedPairMatches ⟨x.1, hl x.1 x.2⟩ (FreeMonoid.toList w).get then
            ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt ⟨x.1, hl x.1 x.2⟩)),
              Q (synchronizedPairColour ⟨x.1, hl x.1 x.2⟩ (FreeMonoid.toList w).get e.1)
                (synchronizedPairColour ⟨x.1, hl x.1 x.2⟩ (FreeMonoid.toList w).get e.2)
          else 0) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.attach_cons, List.map_cons]
        congr 1
        · let p : SynchronizedPairing (FreeMonoid.toList w).length := ⟨a, hl a List.mem_cons_self⟩
          change replicaPairingColourWeight Q (FreeMonoid.toList w).get a =
            if synchronizedPairMatches p (FreeMonoid.toList w).get then _ else 0
          unfold replicaPairingColourWeight replicaPairingCrossWeight
          have hiff : synchronizedPairMatches p (FreeMonoid.toList w).get ↔
              ∀ e ∈ a, (FreeMonoid.toList w).get e.1 = (FreeMonoid.toList w).get e.2 := by
            rw [synchronized_pair_matches_iff]
            exact ⟨fun h e he => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he; exact h i,
              fun h i => h (a.get i) (List.get_mem _ _)⟩
          by_cases hm : synchronizedPairMatches p (FreeMonoid.toList w).get
          · rw [if_pos (hiff.mp hm), if_pos hm]
            exact (synchronized_crossing_product_endpoints p Q (FreeMonoid.toList w).get).symm
          · rw [if_neg (mt hiff.mpr hm), if_neg hm]
        · rw [List.map_map]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact hterm _ (fun _ hx => hx)

/-- Auxiliary lemma: splitting the annihilation sum in `replicaWickColourRec` over `A ++ B` inside
an arbitrary outer prefix `P`. -/
private theorem annihilation_sum_append_ctx {c : ℕ} (Q : Fin c → Fin c → ℝ) (x : Fin c)
    (P A B xs : List (Fin c)) :
    (∑ j : Fin (A ++ B).length,
      (if (A ++ B).get j = x then (((A ++ B).take j.val).map (Q ((A ++ B).get j))).prod else 0) *
        replicaWickColourRec Q (P ++ (A ++ B).eraseIdx j.val) xs) =
    (∑ j : Fin A.length,
      (if A.get j = x then ((A.take j.val).map (Q (A.get j))).prod else 0) *
        replicaWickColourRec Q (P ++ (A.eraseIdx j.val ++ B)) xs) +
    ((A.map (Q x)).prod) * (∑ j : Fin B.length,
      (if B.get j = x then ((B.take j.val).map (Q (B.get j))).prod else 0) *
        replicaWickColourRec Q (P ++ (A ++ B.eraseIdx j.val)) xs) := by
  let e : Fin (A.length + B.length) ≃ Fin (A ++ B).length := finCongr (List.length_append).symm
  rw [← e.sum_comp, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (A ++ B).get (e (Fin.castAdd B.length j)) = A.get j := by
      simp only [List.get_eq_getElem, e, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact List.getElem_append_left j.isLt
    have htake : (A ++ B).take (e (Fin.castAdd B.length j)).val = A.take j.val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact List.take_append_of_le_length j.isLt.le
    have herase : (A ++ B).eraseIdx (e (Fin.castAdd B.length j)).val = A.eraseIdx j.val ++ B := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact List.eraseIdx_append_of_lt_length j.isLt B
    rw [hget, htake, herase]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (A ++ B).get (e (Fin.natAdd A.length j)) = B.get j := by
      simp only [List.get_eq_getElem, e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have htake : (A ++ B).take (e (Fin.natAdd A.length j)).val = A ++ B.take j.val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have herase : (A ++ B).eraseIdx (e (Fin.natAdd A.length j)).val = A ++ B.eraseIdx j.val := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hget, htake, herase]
    split_ifs with hx
    · rw [hx, List.map_append, List.prod_append, mul_assoc]
    · simp

private theorem annihilation_sum_zero_ctx {c : ℕ} (Q : Fin c → Fin c → ℝ) (x : Fin c)
    (P B xs : List (Fin c)) (hx : x ∉ B) :
    (∑ j : Fin B.length,
      (if B.get j = x then ((B.take j.val).map (Q (B.get j))).prod else 0) *
        replicaWickColourRec Q (P ++ B.eraseIdx j.val) xs) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : B.get j ≠ x := fun h => hx (h ▸ List.get_mem _ _)
  rw [if_neg hne, zero_mul]

private theorem annihilation_sum_replicate_zero_ctx {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ)
    (q : ℝ) (hQ00 : Q 0 0 = q) (n : ℕ) (P B xs : List (Fin c)) :
    (∑ j : Fin (List.replicate n (0 : Fin c)).length,
      (if (List.replicate n (0 : Fin c)).get j = (0 : Fin c) then
        (((List.replicate n (0 : Fin c)).take j.val).map
          (Q ((List.replicate n (0 : Fin c)).get j))).prod
      else 0) *
        replicaWickColourRec Q (P ++ ((List.replicate n (0 : Fin c)).eraseIdx j.val ++ B)) xs) =
    qInt q n * replicaWickColourRec Q (P ++ (List.replicate (n - 1) 0 ++ B)) xs := by
  let e : Fin n ≃ Fin (List.replicate n (0 : Fin c)).length := finCongr List.length_replicate.symm
  rw [← e.sum_comp, qInt, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun i =>
    q ^ i * replicaWickColourRec Q (P ++ (List.replicate (n - 1) 0 ++ B)) xs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hil : i.val < n := i.isLt
  have hget : (List.replicate n (0 : Fin c)).get (e i) = 0 := by simp
  have htake : (List.replicate n (0 : Fin c)).take (e i).val = List.replicate i.val 0 := by
    simp only [e, finCongr_apply, Fin.val_cast]
    rw [List.take_replicate, min_eq_left hil.le]
  have herase : (List.replicate n (0 : Fin c)).eraseIdx (e i).val = List.replicate (n - 1) 0 := by
    simp only [e, finCongr_apply, Fin.val_cast]
    rw [List.eraseIdx_replicate]; simp [hil]
  rw [hget, if_pos rfl, htake, herase]
  simp [hQ00]

/-- Unified `qHermiteAlg` Fock evaluation over any zero-free pending tail `tail` (`0 ∉ tail`). -/
theorem wickFockEval_qHermiteAlg_append {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ00 : Q 0 0 = q) (n : ℕ) (tail xs : List (Fin c)) (htail : (0 : Fin c) ∉ tail) :
    wickFockEval Q tail xs (qHermiteAlg q n) =
      replicaWickColourRec Q (List.replicate n 0 ++ tail) xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    match n with
    | 0 => simp [qHermiteAlg, wickFockEval_one]
    | 1 =>
      rw [qHermiteAlg, wickFockEval_ι, replicaWickColourRec]
      have hz := annihilation_sum_zero_ctx Q 0 [] tail xs htail
      simp only [List.nil_append] at hz
      rw [hz, add_zero]; rfl
    | k + 2 =>
      rw [qHermiteAlg, map_sub, map_smul, wickFockEval_mul_ι,
        ih (k + 1) (by omega), ih k (by omega), replicaWickColourRec]
      have hs := annihilation_sum_append_ctx Q 0 [] (List.replicate (k + 1) 0) tail xs
      simp only [List.nil_append] at hs
      rw [hs,
        show (∑ j : Fin (List.replicate (k + 1) (0 : Fin c)).length, _) =
            qInt q (k + 1) * replicaWickColourRec Q (List.replicate k 0 ++ tail) xs from by
          simpa [List.nil_append] using annihilation_sum_replicate_zero_ctx Q q hQ00 (k + 1) [] tail xs,
        annihilation_sum_zero_ctx Q 0 (List.replicate (k + 1) 0) tail xs htail]
      simp only [mul_zero, add_zero, smul_eq_mul]
      have hcons : (0 : Fin c) :: (List.replicate (k + 1) 0 ++ tail) =
          List.replicate (k + 2) 0 ++ tail := rfl
      rw [hcons]; ring

theorem wickFockEval_qHermiteAlg {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ00 : Q 0 0 = q) (n : ℕ) (xs : List (Fin c)) :
    wickFockEval Q [] xs (qHermiteAlg q n) = replicaWickColourRec Q (List.replicate n 0) xs := by
  simpa using wickFockEval_qHermiteAlg_append Q q hQ00 n [] xs (by simp)

/-- Unified `wick1BAlg` Fock evaluation over any pending tail `tail` disjoint from `{0, col}`. -/
theorem wickFockEval_wick1BAlg_append {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (col : Fin c) (hcol : col ≠ 0) (hQ00 : Q 0 0 = q) (hQ0c : Q 0 col = q ^ 2)
    (m n : ℕ) (tail xs : List (Fin c)) (ht0 : (0 : Fin c) ∉ tail) (htc : col ∉ tail) :
    wickFockEval Q tail xs (wick1BAlg q col m n) =
      replicaWickColourRec Q (List.replicate n 0 ++ [col] ++ List.replicate m 0 ++ tail) xs := by
  have hstep_A : ∀ (k m' : ℕ) (ys : List (Fin c)),
      replicaWickColourRec Q (List.replicate k 0 ++ [col] ++ List.replicate m' 0 ++ tail) (0 :: ys) =
        replicaWickColourRec Q (List.replicate (k + 1) 0 ++ [col] ++ List.replicate m' 0 ++ tail) ys +
        qInt q k * replicaWickColourRec Q (List.replicate (k - 1) 0 ++ [col] ++ List.replicate m' 0 ++ tail) ys +
        (q ^ k * q ^ 2 * qInt q m') *
          replicaWickColourRec Q (List.replicate k 0 ++ [col] ++ List.replicate (m' - 1) 0 ++ tail) ys := by
    intro k m' ys
    rw [replicaWickColourRec]
    have hcons : (0 : Fin c) :: (List.replicate k 0 ++ [col] ++ List.replicate m' 0 ++ tail) =
        List.replicate (k + 1) 0 ++ [col] ++ List.replicate m' 0 ++ tail := by
      simp [List.replicate_succ]
    rw [hcons, add_assoc]
    congr 1
    have hassoc : List.replicate k (0 : Fin c) ++ [col] ++ List.replicate m' 0 ++ tail =
        List.replicate k 0 ++ ([col] ++ (List.replicate m' 0 ++ tail)) := by
      simp [List.append_assoc]
    rw [hassoc]
    have hs1 := annihilation_sum_append_ctx Q 0 [] (List.replicate k 0)
      ([col] ++ (List.replicate m' 0 ++ tail)) ys
    simp only [List.nil_append] at hs1
    rw [hs1]
    have h1 := annihilation_sum_replicate_zero_ctx Q q hQ00 k [] ([col] ++ (List.replicate m' 0 ++ tail)) ys
    simp only [List.nil_append] at h1
    simp only [List.append_assoc] at ⊢
    rw [h1]
    congr 1
    have hs2 := annihilation_sum_append_ctx Q 0 (List.replicate k 0) [col] (List.replicate m' 0 ++ tail) ys
    rw [hs2]
    have h2' : (∑ j : Fin ([col] : List (Fin c)).length,
        (if ([col] : List (Fin c)).get j = (0 : Fin c) then
          ((([col] : List (Fin c)).take j.val).map (Q (([col] : List (Fin c)).get j))).prod else 0) *
          replicaWickColourRec Q (List.replicate k 0 ++ (([col] : List (Fin c)).eraseIdx j.val ++
            (List.replicate m' 0 ++ tail))) ys) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      fin_cases j; simp [hcol]
    rw [h2', zero_add]
    have hs3 := annihilation_sum_append_ctx Q 0 (List.replicate k 0 ++ [col])
      (List.replicate m' 0) tail ys
    simp only [List.append_assoc] at hs3
    rw [hs3]
    have h3 := annihilation_sum_replicate_zero_ctx Q q hQ00 m' (List.replicate k 0 ++ [col]) tail ys
    simp only [List.append_assoc] at h3
    rw [h3]
    have h4 := annihilation_sum_zero_ctx Q 0 ((List.replicate k 0 ++ [col]) ++ List.replicate m' 0) tail ys ht0
    simp only [List.append_assoc] at h4
    rw [h4, mul_zero, add_zero]
    simp only [List.map_replicate, List.prod_replicate, List.map_singleton, List.prod_singleton,
      hQ00, hQ0c]
    ring
  induction n using Nat.strong_induction_on generalizing m xs with
  | h n ih =>
    match n with
    | 0 =>
      rw [wick1BAlg, wickFockEval_mul_ι, wickFockEval_qHermiteAlg_append Q q hQ00 m tail (col :: xs) ht0,
        replicaWickColourRec]
      have hnot : col ∉ (List.replicate m (0 : Fin c) ++ tail) := by
        simp [hcol, htc]
      have hz := annihilation_sum_zero_ctx Q col [] (List.replicate m 0 ++ tail) xs hnot
      simp only [List.nil_append] at hz
      rw [hz, add_zero]; simp
    | 1 =>
      cases m with
      | zero =>
        rw [wick1BAlg, wickFockEval_mul_ι, ih 0 (by omega) 0 (0 :: xs), hstep_A 0 0 xs]
        simp [qInt_zero]
      | succ m' =>
        rw [wick1BAlg, map_sub, map_smul, wickFockEval_mul_ι,
          ih 0 (by omega) (m' + 1) (0 :: xs), ih 0 (by omega) m' xs, hstep_A 0 (m' + 1) xs]
        simp only [qInt_zero, zero_mul, add_zero, pow_zero, one_mul, Nat.add_sub_cancel, smul_eq_mul]
        ring
    | k + 2 =>
      cases m with
      | zero =>
        rw [wick1BAlg, map_sub, map_smul, wickFockEval_mul_ι,
          ih (k + 1) (by omega) 0 (0 :: xs), ih k (by omega) 0 xs, hstep_A (k + 1) 0 xs]
        simp only [qInt_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel, smul_eq_mul]
        ring
      | succ m' =>
        rw [wick1BAlg, map_sub, map_sub, map_smul, map_smul, wickFockEval_mul_ι,
          ih (k + 1) (by omega) (m' + 1) (0 :: xs), ih k (by omega) (m' + 1) xs,
          ih (k + 1) (by omega) m' xs, hstep_A (k + 1) (m' + 1) xs]
        simp only [Nat.add_sub_cancel, smul_eq_mul]
        ring

theorem wickFockEval_wick1BAlg {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (col : Fin c) (hcol : col ≠ 0) (hQ00 : Q 0 0 = q) (hQ0c : Q 0 col = q ^ 2)
    (m n : ℕ) (xs : List (Fin c)) :
    wickFockEval Q [] xs (wick1BAlg q col m n) =
      replicaWickColourRec Q (List.replicate n 0 ++ [col] ++ List.replicate m 0) xs := by
  simpa using wickFockEval_wick1BAlg_append Q q col hcol hQ00 hQ0c m n [] xs (by simp) (by simp)

/-- If a color `col` is already in `pending` and never appears in `xs`, `replicaWickColourRec` vanishes. -/
theorem replicaWickColourRec_zero_of_mem_not_mem {c : ℕ} (Q : Fin c → Fin c → ℝ) (col : Fin c) :
    ∀ (xs pend : List (Fin c)), col ∉ xs → col ∈ pend → replicaWickColourRec Q pend xs = 0
  | [], pend, _, hmem => by
    rw [replicaWickColourRec]
    split_ifs with he
    · have hp : pend = [] := List.isEmpty_iff.mp he; subst hp; simp at hmem
    · rfl
  | y :: ys, pend, hnot, hmem => by
    have hyne : y ≠ col := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : col ∉ ys := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [replicaWickColourRec,
      replicaWickColourRec_zero_of_mem_not_mem Q col ys (y :: pend) hnot' (List.mem_cons_of_mem _ hmem),
      zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with heq
    · have hmem' : col ∈ pend.eraseIdx j.val := by
        have hperm : (pend.get j :: pend.eraseIdx j.val).Perm pend := by
          simpa [List.get_eq_getElem] using List.getElem_cons_eraseIdx_perm j.isLt
        rcases List.mem_cons.mp (hperm.mem_iff.mpr hmem) with h1 | h2
        · exact absurd (h1.trans heq) hyne.symm
        · exact h2
      rw [replicaWickColourRec_zero_of_mem_not_mem Q col ys _ hnot' hmem', mul_zero]
    · simp

/-- Exact inner `B`-pair contraction: if `col ≠ 0` and `col ∉ xs`, then
`col * H_k(A) * col` reduces identically to `(q^2)^k * H_k(A)`. -/
theorem wickFockEval_contract_innerB {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (col : Fin c) (hcol : col ≠ 0) (hQ00 : Q 0 0 = q) (hQc0 : Q col 0 = q ^ 2)
    (k : ℕ) (xs : List (Fin c)) (hxs : col ∉ xs) :
    wickFockEval Q [] xs (FreeAlgebra.ι ℝ col * qHermiteAlg q k * FreeAlgebra.ι ℝ col) =
      (q ^ 2) ^ k * wickFockEval Q [] xs (qHermiteAlg q k) := by
  rw [wickFockEval_mul_ι, wickFockEval_ι_mul,
    wickFockEval_qHermiteAlg_append Q q hQ00 k [col] (col :: xs) (by simp [hcol.symm]),
    wickFockEval_qHermiteAlg Q q hQ00 k xs, replicaWickColourRec,
    replicaWickColourRec_zero_of_mem_not_mem Q col xs _ hxs List.mem_cons_self, zero_add]
  have hs := annihilation_sum_append_ctx Q col [] (List.replicate k 0) [col] xs
  simp only [List.nil_append] at hs
  rw [hs]
  have hz : (∑ j : Fin (List.replicate k (0 : Fin c)).length,
      (if (List.replicate k (0 : Fin c)).get j = col then
        (((List.replicate k (0 : Fin c)).take j.val).map
          (Q ((List.replicate k (0 : Fin c)).get j))).prod else 0) *
        replicaWickColourRec Q ((List.replicate k (0 : Fin c)).eraseIdx j.val ++ [col]) xs) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hget : (List.replicate k (0 : Fin c)).get j = 0 := by simp
    rw [hget, if_neg hcol.symm, zero_mul]
  rw [hz, zero_add]
  simp [hQc0]

/-- Exact crossing `B`-pair contraction: if `colR ≠ 0`, `colT ≠ 0`, `colR ≠ colT`, and `colR ∉ xs`,
then `colR * wick1BAlg q colT m n * colR` reduces identically to
`q^4 * (q^2)^(m + n) * wick1BAlg q colT m n`. -/
theorem wickFockEval_contract_crossingB {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (colT colR : Fin c) (hT : colT ≠ 0) (hR : colR ≠ 0) (hRT : colR ≠ colT)
    (hQ00 : Q 0 0 = q) (hQ0T : Q 0 colT = q ^ 2) (hQR0 : Q colR 0 = q ^ 2)
    (hQRT : Q colR colT = q ^ 4)
    (m n : ℕ) (xs : List (Fin c)) (hxs : colR ∉ xs) :
    wickFockEval Q [] xs (FreeAlgebra.ι ℝ colR * wick1BAlg q colT m n * FreeAlgebra.ι ℝ colR) =
      q ^ 4 * (q ^ 2) ^ (m + n) * wickFockEval Q [] xs (wick1BAlg q colT m n) := by
  rw [wickFockEval_mul_ι, wickFockEval_ι_mul,
    wickFockEval_wick1BAlg_append Q q colT hT hQ00 hQ0T m n [colR] (colR :: xs)
      (by simp [hR.symm]) (by simp [hRT.symm]),
    wickFockEval_wick1BAlg Q q colT hT hQ00 hQ0T m n xs, replicaWickColourRec,
    replicaWickColourRec_zero_of_mem_not_mem Q colR xs _ hxs List.mem_cons_self, zero_add]
  let P0 : List (Fin c) := List.replicate n 0 ++ [colT] ++ List.replicate m 0
  have hs := annihilation_sum_append_ctx Q colR [] P0 [colR] xs
  simp only [List.nil_append] at hs
  rw [hs]
  have hnot : colR ∉ P0 := by
    simp [P0, hR, hRT]
  have hz : (∑ j : Fin P0.length,
      (if P0.get j = colR then ((P0.take j.val).map (Q (P0.get j))).prod else 0) *
        replicaWickColourRec Q (P0.eraseIdx j.val ++ [colR]) xs) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : P0.get j ≠ colR := fun h => hnot (h ▸ List.get_mem _ _)
    rw [if_neg hne, zero_mul]
  rw [hz, zero_add]
  have hsingle : (∑ j : Fin ([colR] : List (Fin c)).length,
      (if ([colR] : List (Fin c)).get j = colR then
        ((([colR] : List (Fin c)).take j.val).map (Q (([colR] : List (Fin c)).get j))).prod else 0) *
        replicaWickColourRec Q (P0 ++ ([colR] : List (Fin c)).eraseIdx j.val) xs) =
      replicaWickColourRec Q P0 xs := by
    rw [Fin.sum_univ_def]
    simp
  rw [hsingle]
  simp only [P0, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    List.map_singleton, List.prod_singleton, hQR0, hQRT]
  rw [pow_add]
  ring

/-! ### Three-Distinct-Color Kendall Kernel and Schur-Product Coercivity -/

/-- Inversion count of a permutation `σ ∈ S_3`. -/
def permInvCount (σ : Equiv.Perm (Fin 3)) : ℕ :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- The three pairwise relative-order bits of `σ ∈ S_3` (`σ⁻¹(0) < σ⁻¹(1)`, `σ⁻¹(0) < σ⁻¹(2)`,
`σ⁻¹(1) < σ⁻¹(2)`). -/
def permOrderBit (σ : Equiv.Perm (Fin 3)) : Fin 3 → Bool
  | ⟨0, _⟩ => decide (σ.symm 0 < σ.symm 1)
  | ⟨1, _⟩ => decide (σ.symm 0 < σ.symm 2)
  | ⟨2, _⟩ => decide (σ.symm 1 < σ.symm 2)

theorem permOrderBit_injective : Function.Injective permOrderBit := by
  decide

theorem permInvCount_eq_hamming (σ τ : Equiv.Perm (Fin 3)) :
    permInvCount (σ⁻¹ * τ) =
      ((Finset.univ : Finset (Fin 3)).filter fun k => permOrderBit σ k ≠ permOrderBit τ k).card := by
  revert σ τ; decide

/-- The Kendall crossing kernel `K_{στ} = ρ^{inv(σ⁻¹ τ)}` on `S_3 × S_3`. -/
def kendallKernel (ρ : ℝ) (σ τ : Equiv.Perm (Fin 3)) : ℝ :=
  ρ ^ permInvCount (σ⁻¹ * τ)

/-- Exact product factorization `K_{στ} = ∏_{k < 3} ((1 - ρ) δ_{b_k(σ), b_k(τ)} + ρ)` exhibiting
`K` as the principal restriction of `((1, ρ), (ρ, 1))^{⊗ 3}`. -/
theorem kendallKernel_eq_prod_bits (ρ : ℝ) (σ τ : Equiv.Perm (Fin 3)) :
    kendallKernel ρ σ τ =
      ∏ k : Fin 3, ((1 - ρ) * (if permOrderBit σ k = permOrderBit τ k then 1 else 0) + ρ) := by
  unfold kendallKernel
  rw [permInvCount_eq_hamming]
  have hfac : ∀ k : Fin 3,
      ((1 - ρ) * (if permOrderBit σ k = permOrderBit τ k then 1 else 0) + ρ) =
        if permOrderBit σ k ≠ permOrderBit τ k then ρ else 1 := by
    intro k
    by_cases h : permOrderBit σ k = permOrderBit τ k
    · simp [h]
    · simp [h]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Three-distinct-color Schur-product coercivity theorem: for every `q, ρ ∈ [0, 1]` and every
family `W : S_3 → SynchronizedAlgebra 4`,
`(1 - ρ)^3 ∑_σ ⟨W_σ, W_σ⟩ ≤ ∑_{σ, τ} ρ^{inv(σ⁻¹ τ)} ⟨W_σ, W_τ⟩`
by direct expansion of `((1 - ρ) I_2 + ρ 1 1ᵀ)^{⊗ 3}` and `synchronized_trace_positive`. -/
theorem kendallKernel_schur_coercive {q ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (W : Equiv.Perm (Fin 3) → SynchronizedAlgebra 4) :
    (1 - ρ) ^ 3 * ∑ σ : Equiv.Perm (Fin 3), synchronizedTrace (threeColorQ q) (star (W σ) * W σ) ≤
      ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        kendallKernel ρ σ τ * synchronizedTrace (threeColorQ q) (star (W σ) * W τ) := by
  let Q := threeColorQ q
  have hQ := threeColorQ_mem_Icc hq0 hq1
  have hs := threeColorQ_symm q
  -- Expand `kendallKernel ρ σ τ` over subsets `S : Finset (Fin 3)` via `Finset.prod_add`
  have hexpand : ∀ σ τ : Equiv.Perm (Fin 3),
      kendallKernel ρ σ τ =
        ∑ S : Finset (Fin 3),
          (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
            ∏ k ∈ S, (if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) := by
    intro σ τ
    rw [kendallKernel_eq_prod_bits, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hcompl : (Finset.univ \ S).card = 3 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hcompl]
    ring
  simp_rw [hexpand, Finset.sum_mul]
  have hswap : (∑ σ : Equiv.Perm (Fin 3), ∑ S : Finset (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
      (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
        (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
        synchronizedTrace Q (star (W σ) * W τ)) =
      ∑ S : Finset (Fin 3), (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
            synchronizedTrace Q (star (W σ) * W τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  -- Rewrite LHS double sum
  have hlhs : (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3), ∑ S : Finset (Fin 3),
      (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
        (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
        synchronizedTrace Q (star (W σ) * W τ)) =
      ∑ S : Finset (Fin 3), (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
            synchronizedTrace Q (star (W σ) * W τ) := by
    calc (∑ σ, ∑ τ, ∑ S, _) = ∑ σ, ∑ S, ∑ τ, _ :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = _ := hswap
  rw [hlhs]
  -- Every subset `S` contributes a nonnegative term by grouping over the bit-pattern `c : Fin 3 → Bool`
  have hterm_nonneg : ∀ S : Finset (Fin 3),
      0 ≤ (1 - ρ) ^ S.card * ρ ^ (3 - S.card) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
            synchronizedTrace Q (star (W σ) * W τ) := by
    intro S
    apply mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hρ1) _) (pow_nonneg hρ0 _))
    -- Indicator `∏_{k ∈ S} δ(b_σ(k), b_τ(k)) = ∑_{c : S → Bool} 1_{b_σ|_S = c} 1_{b_τ|_S = c}`
    have hind : ∀ σ τ : Equiv.Perm (Fin 3),
        (∏ k ∈ S, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) =
          ∑ c : S → Bool,
            (if (fun k : S => permOrderBit σ k.1) = c then (1 : ℝ) else 0) *
              (if (fun k : S => permOrderBit τ k.1) = c then (1 : ℝ) else 0) := by
      intro σ τ
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (fun k : S => permOrderBit σ k.1)]
      simp only [Finset.mem_univ, if_true]
      by_cases h : ∀ k ∈ S, permOrderBit σ k = permOrderBit τ k
      · have hfun : (fun k : S => permOrderBit τ k.1) = (fun k : S => permOrderBit σ k.1) := by
          funext k; exact (h k.1 k.2).symm
        rw [if_pos hfun, Finset.prod_eq_one fun k hk => if_pos (h k hk)]
      · push_neg at h
        obtain ⟨k, hk, hne⟩ := h
        have hfun : (fun k : S => permOrderBit τ k.1) ≠ (fun k : S => permOrderBit σ k.1) := by
          intro heq
          exact hne (congrFun heq ⟨k, hk⟩).symm
        rw [if_neg hfun, Finset.prod_eq_zero hk (if_neg hne)]
    simp_rw [hind, Finset.sum_mul]
    have hswap3 : (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3), ∑ c : S → Bool,
        (if (fun k : S => permOrderBit σ k.1) = c then (1 : ℝ) else 0) *
          (if (fun k : S => permOrderBit τ k.1) = c then (1 : ℝ) else 0) *
          synchronizedTrace Q (star (W σ) * W τ)) =
        ∑ c : S → Bool, ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (if (fun k : S => permOrderBit σ k.1) = c then (1 : ℝ) else 0) *
            (if (fun k : S => permOrderBit τ k.1) = c then (1 : ℝ) else 0) *
            synchronizedTrace Q (star (W σ) * W τ) := by
      calc (∑ σ, ∑ τ, ∑ c : S → Bool, _)
          = ∑ σ, ∑ c : S → Bool, ∑ τ, _ := Finset.sum_congr rfl fun σ _ => Finset.sum_comm
        _ = ∑ c : S → Bool, ∑ σ, ∑ τ, _ := Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_nonneg fun c _ => ?_
    have hpos := synchronized_trace_positive Q hQ hs
      (∑ σ ∈ Finset.univ.filter (fun σ => (fun k : S => permOrderBit σ k.1) = c), W σ)
    refine hpos.trans_eq ?_
    rw [star_sum, Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_filter]
    split_ifs with hσ
    · refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hτ <;> simp
    · symm; refine Finset.sum_eq_zero fun τ _ => ?_; simp
  -- Extract the `S = Finset.univ` term and drop the remaining nonnegative terms
  have huniv : (1 - ρ) ^ 3 * ∑ σ : Equiv.Perm (Fin 3), synchronizedTrace Q (star (W σ) * W σ) =
      (1 - ρ) ^ (Finset.univ : Finset (Fin 3)).card * ρ ^ (3 - (Finset.univ : Finset (Fin 3)).card) *
        ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          (∏ k ∈ (Finset.univ : Finset (Fin 3)), if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) *
            synchronizedTrace Q (star (W σ) * W τ) := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hdelta : ∀ τ : Equiv.Perm (Fin 3),
        (∏ k : Fin 3, if permOrderBit σ k = permOrderBit τ k then (1 : ℝ) else 0) =
          if τ = σ then 1 else 0 := by
      intro τ
      by_cases h : τ = σ
      · subst h; simp
      · rw [if_neg h]
        have hne : permOrderBit σ ≠ permOrderBit τ := fun heq => h (permOrderBit_injective heq).symm
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, permOrderBit σ k ≠ permOrderBit τ k := by
          by_contra hall; push_neg at hall; exact hne (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
    simp_rw [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [huniv]
  exact Finset.single_le_sum (fun S _ => hterm_nonneg S) (Finset.mem_univ (Finset.univ : Finset (Fin 3)))

/-! ### Exact Orthonormal `q`-Hermite Correspondence, `η₃` Diagonal Norm, and 1-`B` Projection -/

/-- Orthonormal `q`-Hermite function `e_n(x) = √((q;q)_n) · realHermite lam n x` in `L²(qLaw hl)`. -/
def orthoQHermite (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) * realHermite lam n x

theorem orthoQHermite_continuous (lam : ℝ) (n : ℕ) : Continuous (orthoQHermite lam n) :=
  continuous_const.mul (realHermite_continuous n)

theorem orthoQHermite_zero (lam x : ℝ) : orthoQHermite lam 0 x = 1 := by
  simp [orthoQHermite, canonicalQPochhammerPrefix, realHermite_zero]

theorem orthoQHermite_eq_qHermiteBasis {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x : Cell lam) :
    orthoQHermite lam n x.val = qHermiteBasis hl n x := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hpn : 0 < canonicalQPochhammerPrefix q n := canonical_q_pochhammer_prefix_pos hq0 hq1 n
  unfold orthoQHermite realHermite qHermiteBasis
  dsimp only [ContinuousMap.coe_mk]
  unfold canonicalQNormalizedHermite canonicalQInversePrefix
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change Real.sqrt (canonicalQPochhammerPrefix q n) *
      ((canonicalQPochhammerPrefix q n)⁻¹ * (canonicalCircleQHermite (T := 2 * Real.pi) lam n (mehlerLift lam x.val)).re) =
      (canonicalCircleQHermite (T := 2 * Real.pi) lam n (mehlerLift lam x.val)).re /
        Real.sqrt (canonicalQPochhammerPrefix q n)
  have hsqne : Real.sqrt (canonicalQPochhammerPrefix q n) ≠ 0 := (Real.sqrt_pos.mpr hpn).ne'
  field_simp [hpn.ne', hsqne]
  rw [Real.sq_sqrt hpn.le]

theorem orthoQHermite_abs_le {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |orthoQHermite lam n x| ≤ qHermiteConst lam * ((n : ℝ) + 1) := by
  let pt : Cell lam := ⟨x, hx⟩
  have heq : orthoQHermite lam n x = qHermiteBasis hl n pt := orthoQHermite_eq_qHermiteBasis hl n pt
  rw [heq]
  exact ((qHermiteBasis hl n).norm_coe_le_norm pt).trans (qHermiteBasis_norm_le hl n)

theorem orthoQHermite_orthog {lam : ℝ} (hl : 0 < lam) (k n : ℕ) :
    (∫ y, orthoQHermite lam k y * orthoQHermite lam n y ∂(qLaw hl : Measure ℝ)) =
      if k = n then 1 else 0 := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hpk : 0 < canonicalQPochhammerPrefix q k := canonical_q_pochhammer_prefix_pos hq0 hq1 k
  have hmul : (fun y => orthoQHermite lam k y * orthoQHermite lam n y) =
      fun y => (Real.sqrt (canonicalQPochhammerPrefix q k) *
        Real.sqrt (canonicalQPochhammerPrefix q n)) *
        (realHermite lam k y * realHermite lam n y) := by
    funext y; unfold orthoQHermite; ring
  rw [hmul, integral_const_mul, realHermite_orthog hl k n]
  by_cases hkn : k = n
  · subst hkn
    rw [if_pos rfl, if_pos rfl, Real.mul_self_sqrt hpk.le, mul_inv_cancel₀ hpk.ne']
  · simp [hkn]

theorem orthoQHermite_mehler_eigen {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∫ y, orthoQHermite lam n y * mehlerKernel lam r x y ∂(qLaw hl : Measure ℝ)) =
      r ^ n * orthoQHermite lam n x := by
  have hmul : (fun y => orthoQHermite lam n y * mehlerKernel lam r x y) =
      fun y => Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) *
        (realHermite lam n y * mehlerKernel lam r x y) := by
    funext y; unfold orthoQHermite; ring
  rw [hmul, integral_const_mul, realHermite_mehler_eigen hl hr₀ hr₁ n hx]
  unfold orthoQHermite; ring

/-- Exact identity `(qHermitePoly q n).eval x = √(qFact q n) * orthoQHermite lam n x` on `[-a, a]`. -/
theorem qHermitePoly_eval_eq_ortho {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (qHermitePoly (canonicalHeatQ lam) n).eval x =
      Real.sqrt (qFact (canonicalHeatQ lam) n) * orthoQHermite lam n x := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have ha : bohrRawRadius lam = 2 / Real.sqrt (1 - q) := rfl
  let θ := mehlerLift lam x
  have hθ : (Pinch.coord hl θ).val = x := coord_mehlerLift hl hx
  -- Express `√(qFact q n) * orthoQHermite lam n x` via `canonicalCircleQHermite`:
  -- `√(qFact q n) * √((q;q)_n) * realHermite n x = (1 - q)^{-n/2} * (canonicalCircleQHermite n θ).re`
  have hcirc : ∀ k : ℕ,
      Real.sqrt (qFact q k) * orthoQHermite lam k x =
        (Real.sqrt (1 - q))⁻¹ ^ k * (canonicalCircleQHermite (T := 2 * Real.pi) lam k θ).re := by
    intro k
    have hpk : 0 < canonicalQPochhammerPrefix q k := canonical_q_pochhammer_prefix_pos hq0.le hq1 k
    have hfk : 0 < qFact q k := qFact_pos hq0.le k
    have hrel := qFact_mul_one_sub_pow q k
    have hsq_pow : (Real.sqrt (1 - q)) ^ k = Real.sqrt ((1 - q) ^ k) := by
      clear hpk hfk hrel
      induction k with
      | zero => simp
      | succ j ihj => rw [pow_succ, pow_succ, ihj, Real.sqrt_mul (pow_nonneg h1mq.le j)]
    have hsq_rel : Real.sqrt (qFact q k) * (Real.sqrt (1 - q)) ^ k =
        Real.sqrt (canonicalQPochhammerPrefix q k) := by
      rw [hsq_pow, ← Real.sqrt_mul hfk.le, hrel]
    have hpt : orthoQHermite lam k x =
        (canonicalCircleQHermite (T := 2 * Real.pi) lam k θ).re /
          Real.sqrt (canonicalQPochhammerPrefix q k) := by
      have heq := orthoQHermite_eq_qHermiteBasis hl k ⟨x, hx⟩
      exact heq
    rw [hpt]
    have hsq1 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1mq).ne'
    have hsqpk : Real.sqrt (canonicalQPochhammerPrefix q k) ≠ 0 := (Real.sqrt_pos.mpr hpk).ne'
    rw [← hsq_rel, inv_pow]
    field_simp [hsq1, hsqpk]
  have hXpos : canonicalCircleQPosition θ = (((2 / bohrRawRadius lam) * x : ℝ) : ℂ) := by
    have hr := Pinch.radius_quotient hl θ
    rw [hθ] at hr
    rw [canonicalCircleQPosition]
    have h1 : (fourier (-1) θ + fourier 1 θ : ℂ) = 2 * (((x / bohrRawRadius lam : ℝ) : ℂ)) := by
      rw [hr]; ring
    rw [add_comm, h1]
    push_cast; ring
  rw [hcirc n]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [qHermitePoly, canonical_q_hermite_circle_zero]
    | 1 =>
      have hH1 := canonical_q_hermite_circle_one lam hl θ
      rw [hH1, hXpos, Complex.ofReal_re]
      simp only [qHermitePoly, Polynomial.eval_X, pow_one, ha]
      have hsq1 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1mq).ne'
      field_simp [hsq1]
    | m + 2 =>
      have hrec := canonical_q_hermite_circle_recurrence lam hl θ m
      have hre := congrArg Complex.re hrec
      rw [hXpos] at hre
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.sub_re, Complex.one_re, Complex.one_im, ← Complex.ofReal_pow,
        Complex.sub_im] at hre
      -- `hre : (2 / a * x) * (H_{m+1}).re = (H_{m+2}).re + (1 - q^(m+1)) * (H_m).re`
      simp only [qHermitePoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hsq1 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1mq).ne'
      have h2a : 2 / bohrRawRadius lam = Real.sqrt (1 - q) := by
        rw [ha]; field_simp [hsq1]
      rw [h2a] at hre
      have hqint : qInt q (m + 1) = (1 - q ^ (m + 1)) / (1 - q) := by
        have h1 := qInt_mul_one_sub q (m + 1)
        field_simp [h1mq.ne']; linarith
      rw [hqint]
      have hsq12 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1mq.le
      have hpow1 : (Real.sqrt (1 - q))⁻¹ ^ (m + 2) =
          (Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹ ^ (m + 1) := by ring
      have hpow2 : (Real.sqrt (1 - q))⁻¹ ^ (m + 2) =
          ((1 - q)⁻¹) * (Real.sqrt (1 - q))⁻¹ ^ m := by
        rw [pow_add, inv_pow _ 2, hsq12]; ring
      -- Multiply `hre` by `(Real.sqrt (1 - q))⁻¹ ^ (m + 2)`
      have hscaled : (Real.sqrt (1 - q))⁻¹ ^ (m + 2) *
          (Real.sqrt (1 - q) * x * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 1) θ).re) =
          (Real.sqrt (1 - q))⁻¹ ^ (m + 2) *
          ((canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 2) θ).re +
            (1 - q ^ (m + 1)) * (canonicalCircleQHermite (T := 2 * Real.pi) lam m θ).re) :=
        congrArg _ hre
      have hlhs : (Real.sqrt (1 - q))⁻¹ ^ (m + 2) *
          (Real.sqrt (1 - q) * x * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 1) θ).re) =
          x * ((Real.sqrt (1 - q))⁻¹ ^ (m + 1) * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 1) θ).re) := by
        rw [hpow1]
        have hcancel : (Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q) = 1 := inv_mul_cancel₀ hsq1
        calc (Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q))⁻¹ ^ (m + 1) *
              (Real.sqrt (1 - q) * x * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 1) θ).re)
            = ((Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q)) *
                (x * ((Real.sqrt (1 - q))⁻¹ ^ (m + 1) * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 1) θ).re)) := by
              ring
          _ = _ := by rw [hcancel, one_mul]
      have hrhs : (Real.sqrt (1 - q))⁻¹ ^ (m + 2) *
          ((canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 2) θ).re +
            (1 - q ^ (m + 1)) * (canonicalCircleQHermite (T := 2 * Real.pi) lam m θ).re) =
          (Real.sqrt (1 - q))⁻¹ ^ (m + 2) * (canonicalCircleQHermite (T := 2 * Real.pi) lam (m + 2) θ).re +
          (1 - q ^ (m + 1)) / (1 - q) *
            ((Real.sqrt (1 - q))⁻¹ ^ m * (canonicalCircleQHermite (T := 2 * Real.pi) lam m θ).re) := by
        rw [mul_add]
        congr 1
        rw [hpow2]; ring
      linarith

/-- Evaluating a univariate polynomial `P : ℝ[X]` at `genA` inside `SynchronizedAlgebra c`. -/
def evalPolyA {c : ℕ} [NeZero c] (P : Polynomial ℝ) : SynchronizedAlgebra c :=
  Polynomial.aeval (genA (c := c)) P

theorem evalPolyA_qHermitePoly {c : ℕ} [NeZero c] (q : ℝ) :
    ∀ n : ℕ, evalPolyA (c := c) (qHermitePoly q n) = qHermiteAlg (c := c) q n
  | 0 => by simp [evalPolyA, qHermitePoly, qHermiteAlg]
  | 1 => by simp [evalPolyA, qHermitePoly, qHermiteAlg]
  | n + 2 => by
    have hcomm : genA (c := c) * qHermiteAlg (c := c) q (n + 1) =
        qHermiteAlg (c := c) q (n + 1) * genA (c := c) := by
      have h1 := evalPolyA_qHermitePoly (c := c) q (n + 1)
      rw [← h1]
      unfold evalPolyA
      have hX : genA (c := c) = Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) := by simp
      calc genA (c := c) * Polynomial.aeval (genA (c := c)) (qHermitePoly q (n + 1))
          = Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) * Polynomial.aeval (genA (c := c)) (qHermitePoly q (n + 1)) := by
            rw [← hX]
        _ = Polynomial.aeval (genA (c := c)) ((Polynomial.X : Polynomial ℝ) * qHermitePoly q (n + 1)) := (map_mul _ _ _).symm
        _ = Polynomial.aeval (genA (c := c)) (qHermitePoly q (n + 1) * (Polynomial.X : Polynomial ℝ)) := by rw [mul_comm]
        _ = Polynomial.aeval (genA (c := c)) (qHermitePoly q (n + 1)) * Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) := map_mul _ _ _
        _ = Polynomial.aeval (genA (c := c)) (qHermitePoly q (n + 1)) * genA (c := c) := by rw [← hX]
    simp only [evalPolyA, qHermitePoly, qHermiteAlg, map_sub, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    rw [← evalPolyA, ← evalPolyA, evalPolyA_qHermitePoly (c := c) q (n + 1),
      evalPolyA_qHermitePoly (c := c) q n, hcomm, Algebra.smul_def]

/-- Exact orthogonality of `qHermiteAlg` under `synchronizedTrace Q`:
`synchronizedTrace Q (qHermiteAlg q a * qHermiteAlg q b) = if a = b then qFact q a else 0`. -/
theorem synchronizedTrace_qHermite_orthog {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ00 : Q 0 0 = q) (a b : ℕ) :
    synchronizedTrace Q (qHermiteAlg (c := c) q a * qHermiteAlg (c := c) q b) =
      if a = b then qFact q a else 0 := by
  have hsingle : ∀ k : ℕ, synchronizedTrace Q (qHermiteAlg (c := c) q k) = if k = 0 then 1 else 0 := by
    intro k
    rw [← wickFockEval_nil_eq_synchronizedTrace, wickFockEval_qHermiteAlg Q q hQ00 k []]
    cases k <;> simp [replicaWickColourRec]
  -- Step 2: By strong induction on `b`, for all `a`:
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    match b with
    | 0 =>
      simp only [qHermiteAlg, mul_one, hsingle a]
      split_ifs with h
      · subst h; rfl
      · rfl
    | 1 =>
      rw [qHermiteAlg, ← wickFockEval_nil_eq_synchronizedTrace, wickFockEval_mul_ι,
        wickFockEval_qHermiteAlg Q q hQ00 a [0], replicaWickColourRec]
      have hnext : replicaWickColourRec Q ((0 : Fin c) :: List.replicate a 0) [] = 0 := by
        simp [replicaWickColourRec]
      rw [hnext, zero_add]
      have hsum := annihilation_sum_replicate_zero_ctx Q q hQ00 a [] [] []
      simp only [List.nil_append, List.append_nil] at hsum
      rw [hsum]
      cases a with
      | zero => simp [qInt_zero]
      | succ a' =>
        cases a' with
        | zero => simp [qInt_one, qFact, replicaWickColourRec]
        | succ a'' => simp [replicaWickColourRec]
    | k + 2 =>
      -- `H_a * H_{k+2} = H_a * (H_{k+1} * A - [k+1] H_k) = (H_a * A) * H_{k+1} - [k+1] H_a * H_k`
      -- and `H_a * A = H_{a+1} + [a] H_{a-1}`!
      have hmulA : ∀ m : ℕ, qHermiteAlg (c := c) q m * genA =
          qHermiteAlg (c := c) q (m + 1) + (if m = 0 then 0 else qInt q m • qHermiteAlg (c := c) q (m - 1)) := by
        intro m
        cases m with
        | zero => simp [qHermiteAlg]
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hdef : qHermiteAlg (c := c) q (m' + 2) =
              qHermiteAlg q (m' + 1) * genA - qInt q (m' + 1) • qHermiteAlg q m' := rfl
          rw [hdef]; abel
      have hcommA : ∀ m : ℕ, qHermiteAlg (c := c) q m * genA = genA * qHermiteAlg (c := c) q m := by
        intro m
        rw [← evalPolyA_qHermitePoly (c := c) q m]
        unfold evalPolyA
        have hX : genA (c := c) = Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) := by simp
        calc Polynomial.aeval (genA (c := c)) (qHermitePoly q m) * genA (c := c)
            = Polynomial.aeval (genA (c := c)) (qHermitePoly q m) * Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) := by rw [← hX]
          _ = Polynomial.aeval (genA (c := c)) (qHermitePoly q m * (Polynomial.X : Polynomial ℝ)) := (map_mul _ _ _).symm
          _ = Polynomial.aeval (genA (c := c)) ((Polynomial.X : Polynomial ℝ) * qHermitePoly q m) := by rw [mul_comm]
          _ = Polynomial.aeval (genA (c := c)) (Polynomial.X : Polynomial ℝ) * Polynomial.aeval (genA (c := c)) (qHermitePoly q m) := map_mul _ _ _
          _ = genA (c := c) * Polynomial.aeval (genA (c := c)) (qHermitePoly q m) := by rw [← hX]
      have hstep : qHermiteAlg (c := c) q a * qHermiteAlg (c := c) q (k + 2) =
          (qHermiteAlg q a * genA) * qHermiteAlg q (k + 1) -
            qInt q (k + 1) • (qHermiteAlg q a * qHermiteAlg q k) := by
        change qHermiteAlg q a * (qHermiteAlg q (k + 1) * genA - qInt q (k + 1) • qHermiteAlg q k) = _
        rw [mul_sub, mul_smul_comm, ← mul_assoc, mul_assoc (qHermiteAlg q a), hcommA (k + 1), ← mul_assoc]
      rw [hstep, map_sub, map_smul, hmulA a, add_mul, map_add]
      rw [ih (k + 1) (by omega) (a + 1), ih k (by omega) a]
      cases a with
      | zero =>
        cases k with
        | zero => simp [qInt_one, qFact]
        | succ k' => simp
      | succ a' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_mul_assoc, map_smul,
          ih (k + 1) (by omega) a', smul_eq_mul]
        by_cases h1 : a' + 1 = k + 2
        · have ha' : a' = k + 1 := by omega
          subst ha'
          simp only [show k + 1 + 1 + 1 ≠ k + 1 by omega, show k + 1 + 1 ≠ k by omega,
            ↓reduceIte, zero_add, mul_zero, sub_zero]
          rfl
        · rw [if_neg h1]
          by_cases h2 : a' + 1 = k
          · subst h2
            simp only [show a' ≠ a' + 1 + 1 by omega, ↓reduceIte, mul_zero, add_zero]
            simp only [qFact]
            ring
          · simp only [show a' + 1 + 1 ≠ k + 1 by omega, show a' ≠ k + 1 by omega,
              show a' + 1 ≠ k by omega, ↓reduceIte, mul_zero, add_zero, sub_zero]

/-- Almost every point under `qLaw hl` lies in `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem qLaw_ae_mem_Icc {lam : ℝ} (hl : 0 < lam) :
    ∀ᵐ y ∂(qLaw hl : Measure ℝ), y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  filter_upwards [SourceLimit.supported hl] with y hy
  exact abs_le.mp hy

/-- Every function continuous on `[-bohrRawRadius lam, bohrRawRadius lam]` is `qLaw`-integrable. -/
theorem qLaw_integrable_of_continuousOn {lam : ℝ} (hl : 0 < lam) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    Integrable g (qLaw hl : Measure ℝ) := by
  have h1 : IntegrableOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) (qLaw hl : Measure ℝ) :=
    hg.integrableOn_compact isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (qLaw_ae_mem_Icc hl)] at h1
  exact h1

/-- Exact trace-to-integral identity for ANY univariate polynomial `P : ℝ[X]`:
`synchronizedTrace Q (evalPolyA P) = ∫ x, P.eval x ∂(qLaw hl)`. -/
theorem synchronizedTrace_evalPolyA_eq_integral {c : ℕ} [NeZero c] {lam : ℝ} (hl : 0 < lam)
    (Q : Fin c → Fin c → ℝ) (hQ00 : Q 0 0 = canonicalHeatQ lam) (P : Polynomial ℝ) :
    synchronizedTrace Q (evalPolyA (c := c) P) = ∫ x, P.eval x ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  -- Every polynomial `P` is a finite linear combination of `qHermitePoly q k` (since `qHermitePoly q k`
  -- is monic of degree `k`), and both sides agree on `qHermitePoly q k` (`1` for `k = 0`, `0` for `k ≥ 1`)!
  have hbasis : ∀ (d : ℕ) (R : Polynomial ℝ), R.natDegree ≤ d →
      ∃ coeffs : Fin (d + 1) → ℝ, R = ∑ k : Fin (d + 1), Polynomial.C (coeffs k) * qHermitePoly q k.val := by
    intro d
    induction d with
    | zero =>
      intro R hR
      refine ⟨fun _ => R.coeff 0, ?_⟩
      rw [Fin.sum_univ_one]
      simp only [qHermitePoly, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hR)
    | succ d ih =>
      intro R hR
      let lead := R.coeff (d + 1)
      let R' := R - Polynomial.C lead * qHermitePoly q (d + 1)
      -- Prove `qHermitePoly q k` is monic of degree `k`
      have hmonic : ∀ k : ℕ, (qHermitePoly q k).natDegree = k ∧ (qHermitePoly q k).coeff k = 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          match k with
          | 0 => simp [qHermitePoly]
          | 1 => simp [qHermitePoly]
          | m + 2 =>
            have h1 := ihk (m + 1) (by omega)
            have h0 := ihk m (by omega)
            have hdegX : (Polynomial.X * qHermitePoly q (m + 1)).natDegree = m + 2 := by
              rw [Polynomial.natDegree_X_mul (by intro h; simp [h] at h1)]
              omega
            have hdegC : (Polynomial.C (qInt q (m + 1)) * qHermitePoly q m).natDegree ≤ m :=
              (Polynomial.natDegree_C_mul_le _ _).trans h0.1.le
            have hdeg : (qHermitePoly q (m + 2)).natDegree = m + 2 := by
              rw [qHermitePoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegX]
            refine ⟨hdeg, ?_⟩
            rw [qHermitePoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
            have hcz : (qHermitePoly q m).coeff (m + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [h1.2, hcz, mul_zero, sub_zero]
      have hR'deg : R'.natDegree ≤ d := by
        refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun n hn => ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases heq : n = d + 1
        · subst heq
          rw [(hmonic (d + 1)).2, mul_one, sub_self]
        · have hgt : d + 1 < n := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hmonic (d + 1)).1]; exact hgt),
            mul_zero, sub_zero]
      obtain ⟨c', hc'⟩ := ih R' hR'deg
      refine ⟨Fin.snoc c' lead, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
      rw [← hc']
      simp [R']
  obtain ⟨coeffs, hP⟩ := hbasis P.natDegree P le_rfl
  rw [hP]
  have heval : evalPolyA (c := c) (∑ k : Fin (P.natDegree + 1), Polynomial.C (coeffs k) * qHermitePoly q k.val) =
      ∑ k : Fin (P.natDegree + 1), coeffs k • qHermiteAlg (c := c) q k.val := by
    unfold evalPolyA
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def]
    congr 1
    exact evalPolyA_qHermitePoly q k.val
  rw [heval, map_sum]
  have hint_eq : (∫ x, (∑ k : Fin (P.natDegree + 1),
      Polynomial.C (coeffs k) * qHermitePoly q k.val).eval x ∂(qLaw hl : Measure ℝ)) =
      ∑ k : Fin (P.natDegree + 1), coeffs k * ∫ x, (qHermitePoly q k.val).eval x ∂(qLaw hl : Measure ℝ) := by
    have hfun : (fun x => (∑ k : Fin (P.natDegree + 1),
        Polynomial.C (coeffs k) * qHermitePoly q k.val).eval x) =
        fun x => ∑ k : Fin (P.natDegree + 1), coeffs k * (qHermitePoly q k.val).eval x := by
      funext x; simp [Polynomial.eval_finset_sum]
    rw [hfun, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    · intro k _
      exact qLaw_integrable_of_continuousOn hl
        (continuous_const.mul (qHermitePoly q k.val).continuous).continuousOn
  rw [hint_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have hL : synchronizedTrace Q (qHermiteAlg (c := c) q k.val) = if k.val = 0 then 1 else 0 := by
    have h := synchronizedTrace_qHermite_orthog Q q hQ00 k.val 0
    simp only [qHermiteAlg, mul_one] at h
    rw [h]
    split_ifs with hk
    · rw [hk]; rfl
    · rfl
  have hR : (∫ x, (qHermitePoly q k.val).eval x ∂(qLaw hl : Measure ℝ)) = if k.val = 0 then 1 else 0 := by
    have hae : (fun x => (qHermitePoly q k.val).eval x) =ᵐ[(qLaw hl : Measure ℝ)]
        fun x => Real.sqrt (qFact q k.val) * (orthoQHermite lam k.val x * orthoQHermite lam 0 x) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      rw [qHermitePoly_eval_eq_ortho hl k.val hx, orthoQHermite_zero, mul_one]
    rw [integral_congr_ae hae, integral_const_mul, orthoQHermite_orthog hl k.val 0]
    by_cases hk : k.val = 0
    · simp [hk, qFact]
    · simp [hk]
  rw [hL, hR]

/-! ### Section 1c: Color-Free Contractions, 15-Pairing Split, Exact `1-B` Projection, and `η₃` Coercivity -/

/-- A free-algebra element is `col`-free if no word in its support contains color `col`. -/
def colorFree {c : ℕ} (col : Fin c) (p : SynchronizedAlgebra c) : Prop :=
  ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).support, col ∉ FreeMonoid.toList w

theorem colorFree_zero {c : ℕ} (col : Fin c) : colorFree col 0 := by
  intro w hw; simp at hw

theorem colorFree_one {c : ℕ} (col : Fin c) : colorFree col 1 := by
  intro w hw
  have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (1 : SynchronizedAlgebra c) =
      MonoidAlgebra.single (1 : FreeMonoid (Fin c)) (1 : ℝ) := by
    rw [map_one]; rfl
  rw [h1] at hw
  have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hw1; simp

theorem colorFree_algebraMap {c : ℕ} (col : Fin c) (a : ℝ) :
    colorFree col (algebraMap ℝ (SynchronizedAlgebra c) a) := by
  intro w hw
  have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap ℝ (SynchronizedAlgebra c) a) =
      MonoidAlgebra.single (1 : FreeMonoid (Fin c)) a := by
    rw [AlgEquiv.commutes]; rfl
  rw [h1] at hw
  have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hw1; simp

theorem colorFree_ι {c : ℕ} {col a : Fin c} (h : a ≠ col) :
    colorFree col (FreeAlgebra.ι ℝ a) := by
  intro w hw
  have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℝ a) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : ℝ) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h1] at hw
  have hwa : w = FreeMonoid.of a := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hwa
  simp [h.symm]

theorem colorFree_add {c : ℕ} {col : Fin c} {p r : SynchronizedAlgebra c}
    (hp : colorFree col p) (hr : colorFree col r) : colorFree col (p + r) := by
  classical
  intro w hw
  rw [map_add] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact hp w h
  · exact hr w h

theorem colorFree_smul {c : ℕ} {col : Fin c} (a : ℝ) {p : SynchronizedAlgebra c}
    (hp : colorFree col p) : colorFree col (a • p) := by
  intro w hw
  rw [map_smul] at hw
  exact hp w (Finsupp.support_smul hw)

theorem colorFree_sub {c : ℕ} {col : Fin c} {p r : SynchronizedAlgebra c}
    (hp : colorFree col p) (hr : colorFree col r) : colorFree col (p - r) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ r]
  exact colorFree_add hp (colorFree_smul (-1) hr)

theorem colorFree_mul {c : ℕ} {col : Fin c} {p r : SynchronizedAlgebra c}
    (hp : colorFree col p) (hr : colorFree col r) : colorFree col (p * r) := by
  classical
  intro w hw
  rw [map_mul] at hw
  have hmem := MonoidAlgebra.support_mul _ _ hw
  rcases Finset.mem_mul.mp hmem with ⟨u, hu, v, hv, rfl⟩
  change col ∉ FreeMonoid.toList u ++ FreeMonoid.toList v
  rw [List.mem_append]
  push_neg
  exact ⟨hp u hu, hr v hv⟩

theorem star_smul_sync {c : ℕ} (α : ℝ) (x : SynchronizedAlgebra c) :
    star (α • x) = α • star x := by
  rw [Algebra.smul_def, StarMul.star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes,
    ← Algebra.smul_def]

theorem colorFree_star {c : ℕ} {col : Fin c} {p : SynchronizedAlgebra c}
    (hp : colorFree col p) : colorFree col (star p) := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have hstar_word : ∀ w : FreeMonoid (Fin c),
      star (e.symm (MonoidAlgebra.single w (1 : ℝ))) =
        e.symm (MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) 1) := by
    intro w
    have hword : ∀ l : List (Fin c),
        e.symm (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℝ)) = synchronizedPolynomialWord l := by
      intro l
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℝ)) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_ofList, one_smul]; rfl
    have hrev : ∀ l : List (Fin c),
        star (synchronizedPolynomialWord l) = synchronizedPolynomialWord l.reverse := by
      intro l
      induction l with
      | nil => simp [synchronizedPolynomialWord]
      | cons a t iht =>
        simp only [synchronizedPolynomialWord, List.map_cons, List.prod_cons, StarMul.star_mul,
          FreeAlgebra.star_ι, List.reverse_cons, List.map_append, List.prod_append, List.map_nil,
          List.prod_nil, mul_one]
        rw [← synchronizedPolynomialWord, iht, synchronizedPolynomialWord]
    have hw0 : w = FreeMonoid.ofList (FreeMonoid.toList w) := (FreeMonoid.ofList_toList w).symm
    conv_lhs => rw [hw0]
    rw [hword, hrev, ← hword]
  have hp' : p = ∑ w ∈ (e p).support, (e p w) • e.symm (MonoidAlgebra.single w 1) := by
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [← Finsupp.sum_single (e p)]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, e.apply_symm_apply]
    ext v
    simp
  rw [hp', star_sum]
  refine Finset.sum_induction (p := colorFree col) _ (fun _ _ => colorFree_add) (colorFree_zero col) ?_
  intro w hw
  have hst : star ((e p) w • e.symm (MonoidAlgebra.single w (1 : ℝ))) =
      (e p) w • star (e.symm (MonoidAlgebra.single w (1 : ℝ))) := by
    rw [Algebra.smul_def, StarMul.star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]
  rw [hst, hstar_word]
  refine colorFree_smul _ fun v hv => ?_
  rw [e.apply_symm_apply] at hv
  have hv' : v = FreeMonoid.ofList (FreeMonoid.toList w).reverse :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst hv'
  rw [FreeMonoid.toList_ofList, List.mem_reverse]
  exact hp w hw

theorem colorFree_qHermiteAlg {c : ℕ} [NeZero c] {col : Fin c} (hcol : col ≠ 0) (q : ℝ) :
    ∀ n : ℕ, colorFree col (qHermiteAlg (c := c) q n)
  | 0 => colorFree_one col
  | 1 => colorFree_ι hcol.symm
  | n + 2 => colorFree_sub
      (colorFree_mul (colorFree_qHermiteAlg hcol q (n + 1)) (colorFree_ι hcol.symm))
      (colorFree_smul _ (colorFree_qHermiteAlg hcol q n))

theorem colorFree_evalPolyA {c : ℕ} [NeZero c] {col : Fin c} (hcol : col ≠ 0) (P : Polynomial ℝ) :
    colorFree col (evalPolyA (c := c) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold evalPolyA at hp hq ⊢
    rw [map_add]; exact colorFree_add hp hq
  | monomial n a =>
    unfold evalPolyA
    rw [Polynomial.aeval_monomial]
    refine colorFree_mul (colorFree_algebraMap col a) ?_
    induction n with
    | zero => rw [pow_zero]; exact colorFree_one col
    | succ k ihk => rw [pow_succ]; exact colorFree_mul ihk (colorFree_ι hcol.symm)

theorem colorFree_wick1BAlg {c : ℕ} [NeZero c] {col colT : Fin c} (hcol : col ≠ 0)
    (hT : colT ≠ col) (q : ℝ) : ∀ m n : ℕ, colorFree col (wick1BAlg (c := c) q colT m n)
  | m, 0 => colorFree_mul (colorFree_qHermiteAlg hcol q m) (colorFree_ι hT)
  | 0, 1 => colorFree_mul (colorFree_wick1BAlg hcol hT q 0 0) (colorFree_ι hcol.symm)
  | m + 1, 1 => colorFree_sub
      (colorFree_mul (colorFree_wick1BAlg hcol hT q (m + 1) 0) (colorFree_ι hcol.symm))
      (colorFree_smul _ (colorFree_wick1BAlg hcol hT q m 0))
  | 0, n + 2 => colorFree_sub
      (colorFree_mul (colorFree_wick1BAlg hcol hT q 0 (n + 1)) (colorFree_ι hcol.symm))
      (colorFree_smul _ (colorFree_wick1BAlg hcol hT q 0 n))
  | m + 1, n + 2 => colorFree_sub
      (colorFree_sub
        (colorFree_mul (colorFree_wick1BAlg hcol hT q (m + 1) (n + 1)) (colorFree_ι hcol.symm))
        (colorFree_smul _ (colorFree_wick1BAlg hcol hT q (m + 1) n)))
      (colorFree_smul _ (colorFree_wick1BAlg hcol hT q m (n + 1)))

/-- Helper: `synchronizedTrace Q (X * Y)` expands `Y` into words `w` with `wickFockEval Q [] w X`. -/
theorem synchronizedTrace_mul_eq_sum_wickFockEval {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (X Y : SynchronizedAlgebra c) :
    synchronizedTrace Q (X * Y) =
      ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid Y).support,
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid Y w) *
          wickFockEval Q [] (FreeMonoid.toList w) X := by
  let e : SynchronizedAlgebra c ≃ₐ[ℝ] ℝ[FreeMonoid (Fin c)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have hY : Y = ∑ w ∈ (e Y).support, (e Y w) • synchronizedPolynomialWord (FreeMonoid.toList w) := by
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [← Finsupp.sum_single (e Y)]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul]
    have hsw : e (synchronizedPolynomialWord (FreeMonoid.toList w)) = MonoidAlgebra.single w 1 := by
      have h1 : synchronizedPolynomialWord (FreeMonoid.toList w) = e.symm (MonoidAlgebra.single w 1) := by
        change synchronizedPolynomialWord (FreeMonoid.toList w) =
          MonoidAlgebra.lift ℝ (SynchronizedAlgebra c) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
            (MonoidAlgebra.single w 1)
        rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply, one_smul]; rfl
      rw [h1, e.apply_symm_apply]
    rw [hsw]
    ext v; simp
  conv_lhs => rw [hY, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  rw [← wickFockEval_nil_eq_synchronizedTrace]
  -- `wickFockEval Q [] [] (X * synchronizedPolynomialWord l) = wickFockEval Q [] l X`
  have hshift : ∀ (l : List (Fin c)) (Z : SynchronizedAlgebra c) (xs : List (Fin c)),
      wickFockEval Q [] xs (Z * synchronizedPolynomialWord l) = wickFockEval Q [] (l ++ xs) Z := by
    intro l
    induction l with
    | nil => intro Z xs; simp [synchronizedPolynomialWord]
    | cons a t iht =>
      intro Z xs
      simp only [synchronizedPolynomialWord, List.map_cons, List.prod_cons, ← mul_assoc]
      rw [← synchronizedPolynomialWord, iht (Z * FreeAlgebra.ι ℝ a) xs, wickFockEval_mul_ι]
      simp
  simpa using hshift (FreeMonoid.toList w) X []

/-- Exact in-place inner `B`-pair contraction inside `synchronizedTrace`:
if `p` and `r` are `col`-free, then `col * H_k(A) * col` reduces to `(q^2)^k H_k(A)`. -/
theorem synchronizedTrace_contract_innerB {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (col : Fin c) (hcol : col ≠ 0) (hQ00 : Q 0 0 = q) (hQ0c : Q 0 col = q ^ 2)
    (k : ℕ) {p r : SynchronizedAlgebra c} (hp : colorFree col p) (hr : colorFree col r) :
    synchronizedTrace Q (p * (FreeAlgebra.ι ℝ col * qHermiteAlg q k * FreeAlgebra.ι ℝ col) * r) =
      (q ^ 2) ^ k * synchronizedTrace Q (p * qHermiteAlg q k * r) := by
  have hcyc1 : synchronizedTrace Q (p * (FreeAlgebra.ι ℝ col * qHermiteAlg q k * FreeAlgebra.ι ℝ col) * r) =
      synchronizedTrace Q ((FreeAlgebra.ι ℝ col * qHermiteAlg q k * FreeAlgebra.ι ℝ col) * (r * p)) := by
    rw [mul_assoc p, synchronized_trace_cyclic Q hQ hs, mul_assoc]
  have hcyc2 : synchronizedTrace Q (p * qHermiteAlg q k * r) =
      synchronizedTrace Q (qHermiteAlg q k * (r * p)) := by
    rw [mul_assoc p, synchronized_trace_cyclic Q hQ hs, mul_assoc]
  rw [hcyc1, hcyc2, synchronizedTrace_mul_eq_sum_wickFockEval,
    synchronizedTrace_mul_eq_sum_wickFockEval, Finset.mul_sum]
  have hfree : colorFree col (r * p) := colorFree_mul hr hp
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [wickFockEval_contract_innerB Q q col hcol hQ00 (by rw [hs, hQ0c]) k _ (hfree w hw)]
  ring

/-- Exact in-place crossing `B`-pair contraction inside `synchronizedTrace`:
if `p` and `r` are `colR`-free, then `colR * W_{m,n}(A, colT) * colR` reduces to
`q^4 * (q^2)^(m + n) * W_{m,n}(A, colT)`. -/
theorem synchronizedTrace_contract_crossingB {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (colT colR : Fin c) (hT : colT ≠ 0) (hR : colR ≠ 0) (hRT : colR ≠ colT)
    (hQ00 : Q 0 0 = q) (hQ0T : Q 0 colT = q ^ 2) (hQR0 : Q colR 0 = q ^ 2)
    (hQRT : Q colR colT = q ^ 4)
    (m n : ℕ) {p r : SynchronizedAlgebra c} (hp : colorFree colR p) (hr : colorFree colR r) :
    synchronizedTrace Q (p * (FreeAlgebra.ι ℝ colR * wick1BAlg q colT m n * FreeAlgebra.ι ℝ colR) * r) =
      q ^ 4 * (q ^ 2) ^ (m + n) * synchronizedTrace Q (p * wick1BAlg q colT m n * r) := by
  have hcyc1 : synchronizedTrace Q (p * (FreeAlgebra.ι ℝ colR * wick1BAlg q colT m n * FreeAlgebra.ι ℝ colR) * r) =
      synchronizedTrace Q ((FreeAlgebra.ι ℝ colR * wick1BAlg q colT m n * FreeAlgebra.ι ℝ colR) * (r * p)) := by
    rw [mul_assoc p, synchronized_trace_cyclic Q hQ hs, mul_assoc]
  have hcyc2 : synchronizedTrace Q (p * wick1BAlg q colT m n * r) =
      synchronizedTrace Q (wick1BAlg q colT m n * (r * p)) := by
    rw [mul_assoc p, synchronized_trace_cyclic Q hQ hs, mul_assoc]
  rw [hcyc1, hcyc2, synchronizedTrace_mul_eq_sum_wickFockEval,
    synchronizedTrace_mul_eq_sum_wickFockEval, Finset.mul_sum]
  have hfree : colorFree colR (r * p) := colorFree_mul hr hp
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [wickFockEval_contract_crossingB Q q colT colR hT hR hRT hQ00 hQ0T hQR0 hQRT m n _ (hfree w hw)]
  ring

/-- Polynomial Mehler operator `M_{q^2}` acting on `ℝ[X]` by `H_k ↦ (q^2)^k H_k`. -/
def qHermiteCoeffs (q : ℝ) : ℕ → Polynomial ℝ → List ℝ
  | 0, P => [P.coeff 0]
  | d + 1, P =>
    let lead := P.coeff (d + 1)
    qHermiteCoeffs q d (P - Polynomial.C lead * qHermitePoly q (d + 1)) ++ [lead]

theorem qHermitePoly_monic_deg (q : ℝ) :
    ∀ k : ℕ, (qHermitePoly q k).natDegree = k ∧ (qHermitePoly q k).coeff k = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [qHermitePoly]
    | 1 => simp [qHermitePoly]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hdegX : (Polynomial.X * qHermitePoly q (m + 1)).natDegree = m + 2 := by
        rw [Polynomial.natDegree_X_mul (by intro h; simp [h] at h1)]; omega
      have hdegC : (Polynomial.C (qInt q (m + 1)) * qHermitePoly q m).natDegree ≤ m :=
        (Polynomial.natDegree_C_mul_le _ _).trans h0.1.le
      have hdeg : (qHermitePoly q (m + 2)).natDegree = m + 2 := by
        rw [qHermitePoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegX]
      refine ⟨hdeg, ?_⟩
      rw [qHermitePoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hcz : (qHermitePoly q m).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1.2, hcz, mul_zero, sub_zero]

theorem qHermiteCoeffs_length (q : ℝ) : ∀ d P, (qHermiteCoeffs q d P).length = d + 1
  | 0, _ => rfl
  | d + 1, P => by simp [qHermiteCoeffs, qHermiteCoeffs_length q d]

theorem qHermiteCoeffs_reconstruct (q : ℝ) :
    ∀ (d : ℕ) (P : Polynomial ℝ), P.natDegree ≤ d →
      P = ∑ k : Fin (d + 1),
        Polynomial.C ((qHermiteCoeffs q d P).get (k.cast (qHermiteCoeffs_length q d P).symm)) *
          qHermitePoly q k.val
  | 0, P, hP => by
    rw [Fin.sum_univ_one]
    simp only [qHermiteCoeffs, qHermitePoly, mul_one, List.get_eq_getElem]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
  | d + 1, P, hP => by
    let lead := P.coeff (d + 1)
    let P' := P - Polynomial.C lead * qHermitePoly q (d + 1)
    have hP'deg : P'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases heq : n = d + 1
      · subst heq; rw [(qHermitePoly_monic_deg q (d + 1)).2, mul_one, sub_self]
      · have hgt : d + 1 < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(qHermitePoly_monic_deg q (d + 1)).1]; exact hgt),
          mul_zero, sub_zero]
    have ih := qHermiteCoeffs_reconstruct q d P' hP'deg
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin (d + 1),
        (qHermiteCoeffs q (d + 1) P).get (k.castSucc.cast (qHermiteCoeffs_length q (d + 1) P).symm) =
          (qHermiteCoeffs q d P').get (k.cast (qHermiteCoeffs_length q d P').symm) := by
      intro k
      simp only [qHermiteCoeffs, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
      exact List.getElem_append_left (by rw [qHermiteCoeffs_length]; exact k.isLt)
    have hlast : (qHermiteCoeffs q (d + 1) P).get
        ((Fin.last (d + 1)).cast (qHermiteCoeffs_length q (d + 1) P).symm) = lead := by
      simp only [qHermiteCoeffs, List.get_eq_getElem, Fin.val_cast, Fin.val_last]
      rw [List.getElem_append_right (by rw [qHermiteCoeffs_length])]
      simp [qHermiteCoeffs_length, lead]
    simp_rw [hcast, hlast, Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    simp [P']

/-- Mehler polynomial operator `polyMehler q P = ∑ c_k (q^2)^k H_k` where `P = ∑ c_k H_k`. -/
def polyMehler (q : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k : Fin (P.natDegree + 1),
    Polynomial.C ((qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
      (q ^ 2) ^ k.val) * qHermitePoly q k.val

theorem synchronizedTrace_contract_innerB_poly {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (col : Fin c) (hcol : col ≠ 0) (hQ00 : Q 0 0 = q) (hQ0c : Q 0 col = q ^ 2)
    (P : Polynomial ℝ) {p r : SynchronizedAlgebra c} (hp : colorFree col p) (hr : colorFree col r) :
    synchronizedTrace Q (p * (FreeAlgebra.ι ℝ col * evalPolyA P * FreeAlgebra.ι ℝ col) * r) =
      synchronizedTrace Q (p * evalPolyA (polyMehler q P) * r) := by
  have hP := qHermiteCoeffs_reconstruct q P.natDegree P le_rfl
  let coeff (k : Fin (P.natDegree + 1)) :=
    (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm)
  have hevP : evalPolyA (c := c) P = ∑ k : Fin (P.natDegree + 1), coeff k • qHermiteAlg q k.val := by
    conv_lhs => rw [hP]
    unfold evalPolyA
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, ← evalPolyA, evalPolyA_qHermitePoly]
  have hevM : evalPolyA (c := c) (polyMehler q P) =
      ∑ k : Fin (P.natDegree + 1), (coeff k * (q ^ 2) ^ k.val) • qHermiteAlg q k.val := by
    unfold polyMehler evalPolyA
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, ← evalPolyA, evalPolyA_qHermitePoly]
  rw [hevP, hevM]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [synchronizedTrace_contract_innerB Q q hQ hs col hcol hQ00 hQ0c k.val hp hr]
  ring

theorem polyMehler_eval_eq_integral {lam : ℝ} (hl : 0 < lam) (P : Polynomial ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (polyMehler (canonicalHeatQ lam) P).eval x =
      ∫ y, P.eval y * mehlerKernel lam (canonicalHeatQ lam ^ 2) x y ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr1 : q ^ 2 < 1 := by nlinarith
  have hP := qHermiteCoeffs_reconstruct q P.natDegree P le_rfl
  let coeff (k : Fin (P.natDegree + 1)) :=
    (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm)
  have hlhs : (polyMehler q P).eval x =
      ∑ k : Fin (P.natDegree + 1),
        coeff k * (q ^ 2) ^ k.val * (qHermitePoly q k.val).eval x := by
    unfold polyMehler
    rw [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [coeff]
  rw [hlhs]
  have hrhs_fun : (fun y => P.eval y * mehlerKernel lam (q ^ 2) x y) =
      fun y => ∑ k : Fin (P.natDegree + 1),
        coeff k * ((qHermitePoly q k.val).eval y * mehlerKernel lam (q ^ 2) x y) := by
    funext y
    conv_lhs => rw [hP, Polynomial.eval_finset_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simp [coeff]; ring
  rw [hrhs_fun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have hae : (fun y => (qHermitePoly q k.val).eval y * mehlerKernel lam (q ^ 2) x y) =ᵐ[(qLaw hl : Measure ℝ)]
        fun y => Real.sqrt (qFact q k.val) * (orthoQHermite lam k.val y * mehlerKernel lam (q ^ 2) x y) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with y hy
      rw [qHermitePoly_eval_eq_ortho hl k.val hy]; ring
    rw [integral_congr_ae hae, integral_const_mul, orthoQHermite_mehler_eigen hl hr0 hr1 k.val hx,
      qHermitePoly_eval_eq_ortho hl k.val hx]
    ring
  · intro k _
    have hcont : ContinuousOn (fun y => coeff k * ((qHermitePoly q k.val).eval y *
        mehlerKernel lam (q ^ 2) x y)) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      continuousOn_const.mul ((qHermitePoly q k.val).continuous.continuousOn.mul
        (mehlerKernel_continuousOn_right hl hr0 hr1 hx))
    exact qLaw_integrable_of_continuousOn hl hcont

/-- One right-multiplication step of a `wick1BAlg` expansion list by `genA`. -/
def wick1BStepA (q : ℝ) : List (ℝ × ℕ × ℕ) → List (ℝ × ℕ × ℕ)
  | [] => []
  | (α, 0, 0) :: t => (α, 0, 1) :: wick1BStepA q t
  | (α, m + 1, 0) :: t =>
      (α, m + 1, 1) :: (α * (q ^ 2 * qInt q (m + 1)), m, 0) :: wick1BStepA q t
  | (α, 0, n + 1) :: t =>
      (α, 0, n + 2) :: (α * qInt q (n + 1), 0, n) :: wick1BStepA q t
  | (α, m + 1, n + 1) :: t =>
      (α, m + 1, n + 2) ::
        (α * qInt q (n + 1), m + 1, n) ::
        (α * (q ^ (n + 1) * q ^ 2 * qInt q (m + 1)), m, n + 1) ::
        wick1BStepA q t

/-- Evaluate a `wick1BAlg` expansion list into `SynchronizedAlgebra c`. -/
def evalWick1BList {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c) :
    List (ℝ × ℕ × ℕ) → SynchronizedAlgebra c
  | [] => 0
  | (α, m, n) :: t => α • wick1BAlg q col m n + evalWick1BList q col t

/-- Contract a `wick1BAlg` expansion list under `colR * (...) * colR`, weighting each `(m, n)`
by `q^4 * (q^2)^(m + n)`. -/
def contractWick1BList {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c) :
    List (ℝ × ℕ × ℕ) → SynchronizedAlgebra c
  | [] => 0
  | (α, m, n) :: t => (α * (q ^ 4 * (q ^ 2) ^ (m + n))) • wick1BAlg q col m n +
      contractWick1BList q col t

theorem evalWick1BList_stepA {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c) (L : List (ℝ × ℕ × ℕ)) :
    evalWick1BList (c := c) q col (wick1BStepA q L) = evalWick1BList q col L * genA := by
  induction L with
  | nil => simp [wick1BStepA, evalWick1BList]
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    cases m with
    | zero =>
      cases n with
      | zero =>
        simp only [wick1BStepA, evalWick1BList, ih, add_mul, smul_mul_assoc]
        rfl
      | succ n' =>
        simp only [wick1BStepA, evalWick1BList, ih, add_mul, smul_mul_assoc]
        have hdef : wick1BAlg (c := c) q col 0 (n' + 2) =
            wick1BAlg q col 0 (n' + 1) * genA - qInt q (n' + 1) • wick1BAlg q col 0 n' := rfl
        rw [hdef, smul_sub, smul_smul]; abel
    | succ m' =>
      cases n with
      | zero =>
        simp only [wick1BStepA, evalWick1BList, ih, add_mul, smul_mul_assoc]
        have hdef : wick1BAlg (c := c) q col (m' + 1) 1 =
            wick1BAlg q col (m' + 1) 0 * genA - (q ^ 2 * qInt q (m' + 1)) • wick1BAlg q col m' 0 := rfl
        rw [hdef, smul_sub, smul_smul]; abel
      | succ n' =>
        simp only [wick1BStepA, evalWick1BList, ih, add_mul, smul_mul_assoc]
        have hdef : wick1BAlg (c := c) q col (m' + 1) (n' + 2) =
            wick1BAlg q col (m' + 1) (n' + 1) * genA -
              qInt q (n' + 1) • wick1BAlg q col (m' + 1) n' -
              (q ^ (n' + 1) * q ^ 2 * qInt q (m' + 1)) • wick1BAlg q col m' (n' + 1) := rfl
        rw [hdef, smul_sub, smul_sub, smul_smul, smul_smul]; abel

/-- Expansion list of `qHermiteAlg q m * ι col * genA ^ n` in the `wick1BAlg` basis. -/
def wick1BExpandMonomial (q : ℝ) (m : ℕ) : ℕ → List (ℝ × ℕ × ℕ)
  | 0 => [(1, m, 0)]
  | n + 1 => wick1BStepA q (wick1BExpandMonomial q m n)

theorem evalWick1BList_expandMonomial {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c) (m n : ℕ) :
    evalWick1BList (c := c) q col (wick1BExpandMonomial q m n) =
      qHermiteAlg q m * FreeAlgebra.ι ℝ col * genA ^ n := by
  induction n with
  | zero => simp [wick1BExpandMonomial, evalWick1BList, wick1BAlg]
  | succ k ih =>
    rw [wick1BExpandMonomial, evalWick1BList_stepA, ih, pow_succ, ← mul_assoc]

/-- Expansion list of `qHermiteAlg q m * ι col * evalPolyA R` in the `wick1BAlg` basis. -/
def wick1BExpandPolyRight (q : ℝ) (m : ℕ) (R : Polynomial ℝ) : List (ℝ × ℕ × ℕ) :=
  (List.range (R.natDegree + 1)).flatMap fun k =>
    (wick1BExpandMonomial q m k).map fun t => (R.coeff k * t.1, t.2.1, t.2.2)

theorem evalWick1BList_append {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c)
    (L₁ L₂ : List (ℝ × ℕ × ℕ)) :
    evalWick1BList (c := c) q col (L₁ ++ L₂) =
      evalWick1BList q col L₁ + evalWick1BList q col L₂ := by
  induction L₁ with
  | nil => simp [evalWick1BList]
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    simp only [List.cons_append, evalWick1BList, ih, add_assoc]

theorem evalWick1BList_scale {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c)
    (a : ℝ) (L : List (ℝ × ℕ × ℕ)) :
    evalWick1BList (c := c) q col (L.map fun t => (a * t.1, t.2.1, t.2.2)) =
      a • evalWick1BList q col L := by
  induction L with
  | nil => simp [evalWick1BList]
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    simp only [List.map_cons, evalWick1BList, ih, smul_add, smul_smul]

theorem evalWick1BList_expandPolyRight {c : ℕ} [NeZero c] (q : ℝ) (col : Fin c)
    (m : ℕ) (R : Polynomial ℝ) :
    evalWick1BList (c := c) q col (wick1BExpandPolyRight q m R) =
      qHermiteAlg q m * FreeAlgebra.ι ℝ col * evalPolyA R := by
  unfold wick1BExpandPolyRight
  have hflat : ∀ l : List ℕ,
      evalWick1BList (c := c) q col (l.flatMap fun k =>
          (wick1BExpandMonomial q m k).map fun t => (R.coeff k * t.1, t.2.1, t.2.2)) =
        (l.map fun k => R.coeff k • (qHermiteAlg q m * FreeAlgebra.ι ℝ col * genA ^ k)).sum := by
    intro l
    induction l with
    | nil => simp [evalWick1BList]
    | cons k tl ih =>
      simp only [List.flatMap_cons, evalWick1BList_append, evalWick1BList_scale,
        evalWick1BList_expandMonomial, List.map_cons, List.sum_cons, ih]
  have hrange : ∀ (n : ℕ) (f : ℕ → SynchronizedAlgebra c),
      ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    intro n f
    induction n with
    | zero => simp
    | succ j ihj =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ihj]
  rw [hflat, hrange]
  have hR : evalPolyA (c := c) R = ∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k • genA ^ k := by
    unfold evalPolyA
    rw [Polynomial.aeval_eq_sum_range]
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm]

theorem synchronizedTrace_contract_crossingB_list {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ) (q : ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i)
    (colT colR : Fin c) (hT : colT ≠ 0) (hR : colR ≠ 0) (hRT : colR ≠ colT)
    (hQ00 : Q 0 0 = q) (hQ0T : Q 0 colT = q ^ 2) (hQR0 : Q colR 0 = q ^ 2)
    (hQRT : Q colR colT = q ^ 4)
    (L : List (ℝ × ℕ × ℕ)) {p r : SynchronizedAlgebra c}
    (hp : colorFree colR p) (hr : colorFree colR r) :
    synchronizedTrace Q (p * (FreeAlgebra.ι ℝ colR * evalWick1BList q colT L * FreeAlgebra.ι ℝ colR) * r) =
      synchronizedTrace Q (p * contractWick1BList q colT L * r) := by
  induction L with
  | nil => simp [evalWick1BList, contractWick1BList]
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    simp only [evalWick1BList, contractWick1BList, mul_add, add_mul, map_add,
      mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    rw [ih, synchronizedTrace_contract_crossingB Q q hQ hs colT colR hT hR hRT hQ00 hQ0T hQR0 hQRT m n hp hr]
    ring

theorem colorFree_contractWick1BList {c : ℕ} [NeZero c] {col colT : Fin c} (hcol : col ≠ 0)
    (hT : colT ≠ col) (q : ℝ) (L : List (ℝ × ℕ × ℕ)) :
    colorFree col (contractWick1BList (c := c) q colT L) := by
  induction L with
  | nil => exact colorFree_zero col
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    exact colorFree_add (colorFree_smul _ (colorFree_wick1BAlg hcol hT q m n)) ih

/-! #### Exact 6-`B` and 4-`B` Pairing Splitting Identities -/

theorem permInvCount_inv (π : Equiv.Perm (Fin 3)) : permInvCount π⁻¹ = permInvCount π := by
  revert π; decide

/-- The partner involution induced on `Fin k` by a `SynchronizedPairing k`. -/
def pairPartner {k : ℕ} (p : SynchronizedPairing k) (j : Fin k) : Fin k :=
  let e := replicaPairingEndpoints p.val p.property
  e ((e.symm j).1, !(e.symm j).2)

theorem pairPartner_involutive {k : ℕ} (p : SynchronizedPairing k) (j : Fin k) :
    pairPartner p (pairPartner p j) = j := by
  unfold pairPartner
  simp

theorem pairPartner_ne {k : ℕ} (p : SynchronizedPairing k) (j : Fin k) :
    pairPartner p j ≠ j := by
  unfold pairPartner
  intro h
  dsimp only at h
  let e := replicaPairingEndpoints p.val p.property
  have h' : e ((e.symm j).1, !(e.symm j).2) = e (e.symm j) := by
    simpa only [e.apply_symm_apply] using h
  have h2 := congrArg Prod.snd (e.injective h')
  cases (e.symm j).2 <;> simp at h2

theorem pairPartner_matches {k c : ℕ} (p : SynchronizedPairing k) (C : Fin k → Fin c)
    (hp : synchronizedPairMatches p C) (j : Fin k) :
    C (pairPartner p j) = C j := by
  unfold pairPartner
  dsimp only
  let e := replicaPairingEndpoints p.val p.property
  change C (e ((e.symm j).1, !(e.symm j).2)) = C j
  let i := (e.symm j).1
  have h1 := (synchronized_pair_matches_iff p C).mp hp i
  have hf : e (i, false) = (p.val.get i).1 :=
    replica_pairing_endpoints_false p.val p.property i
  have ht : e (i, true) = (p.val.get i).2 :=
    replica_pairing_endpoints_true p.val p.property i
  cases hb : (e.symm j).2 with
  | false =>
    have hj : j = (p.val.get i).1 := by
      calc j = e (e.symm j) := (e.apply_symm_apply j).symm
        _ = e (i, false) := by rw [← hb]
        _ = (p.val.get i).1 := hf
    change C (e (i, !false)) = C j
    rw [Bool.not_false, ht, hj]; exact h1.symm
  | true =>
    have hj : j = (p.val.get i).2 := by
      calc j = e (e.symm j) := (e.apply_symm_apply j).symm
        _ = e (i, true) := by rw [← hb]
        _ = (p.val.get i).2 := ht
    change C (e (i, !true)) = C j
    rw [Bool.not_true, hf, hj]; exact h1

theorem mem_pairing_iff_pairPartner {k : ℕ} (p : SynchronizedPairing k) (a b : Fin k) :
    (a, b) ∈ p.val ↔ a < b ∧ pairPartner p a = b := by
  let e := replicaPairingEndpoints p.val p.property
  have ho := replica_pairings_ordered _ (replica_finRange_pairwise_lt k) p.val p.property
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hab : a < b := ho.1 (a, b) hm
    refine ⟨hab, ?_⟩
    have ha : e (i, false) = a := by
      rw [replica_pairing_endpoints_false]; exact congrArg Prod.fst hi
    have hb : e (i, true) = b := by
      rw [replica_pairing_endpoints_true]; exact congrArg Prod.snd hi
    unfold pairPartner
    have hsym : e.symm a = (i, false) := by rw [← ha, e.symm_apply_apply]
    change e ((e.symm a).1, !(e.symm a).2) = b
    rw [hsym]; exact hb
  · rintro ⟨hab, hpart⟩
    cases hb : (e.symm a).2 with
    | false =>
      have ha : (p.val.get (e.symm a).1).1 = a := by
        rw [← replica_pairing_endpoints_false p.val p.property, ← hb, e.apply_symm_apply]
      have hb' : (p.val.get (e.symm a).1).2 = b := by
        rw [← replica_pairing_endpoints_true p.val p.property]
        unfold pairPartner at hpart
        change e ((e.symm a).1, !(e.symm a).2) = b at hpart
        simpa [hb] using hpart
      have hpair : p.val.get (e.symm a).1 = (a, b) := Prod.ext ha hb'
      rw [← hpair]; exact List.get_mem _ _
    | true =>
      have ha : (p.val.get (e.symm a).1).2 = a := by
        rw [← replica_pairing_endpoints_true p.val p.property, ← hb, e.apply_symm_apply]
      have hb' : (p.val.get (e.symm a).1).1 = b := by
        rw [← replica_pairing_endpoints_false p.val p.property]
        unfold pairPartner at hpart
        change e ((e.symm a).1, !(e.symm a).2) = b at hpart
        simpa [hb] using hpart
      have hlt : b < a := by
        have hm := List.get_mem p.val (e.symm a).1
        have hpair : p.val.get (e.symm a).1 = (b, a) := Prod.ext hb' ha
        rw [hpair] at hm
        exact ho.1 (b, a) hm
      exact (lt_asymm hab hlt).elim

/-- Fixed-point-free involution dichotomy on `Fin 6`: either exactly 1 through-pair between
`{0, 1, 2}` and `{3, 4, 5}`, or all 3 pairs go through via a unique `π ∈ S_3`. -/
theorem fpf_involution_fin6_dichotomy (f : Fin 6 → Fin 6)
    (hinv : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a) :
    (∃ c₁ c₂ : Fin 3, f (Fin.castAdd 3 c₁) = Fin.natAdd 3 c₂ ∧
        ∀ i : Fin 3, i ≠ c₁ → (f (Fin.castAdd 3 i)).val < 3) ∨
    (∃ π : Equiv.Perm (Fin 3), ∀ a : Fin 3, f (Fin.castAdd 3 (Fin.rev a)) = Fin.natAdd 3 (π a)) := by
  have hinj : Function.Injective f := fun a b h => by rw [← hinv a, ← hinv b, h]
  let S : Finset (Fin 3) := Finset.univ.filter fun i => (f (Fin.castAdd 3 i)).val < 3
  -- Test each element of `Fin 3` explicitly
  by_cases h0 : (f ⟨0, by decide⟩).val < 3
  · -- `0` pairs with `1` or `2`, leaving the third as the unique through-line
    have h0ne : f ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := hne _
    by_cases h01 : f ⟨0, by decide⟩ = ⟨1, by decide⟩
    · have h10 : f ⟨1, by decide⟩ = ⟨0, by decide⟩ := by rw [← h01, hinv]
      have h2ge : ¬ (f ⟨2, by decide⟩).val < 3 := by
        intro hlt
        have h2v : (f ⟨2, by decide⟩).val = 0 ∨ (f ⟨2, by decide⟩).val = 1 ∨ (f ⟨2, by decide⟩).val = 2 := by omega
        rcases h2v with hv | hv | hv
        · have : f ⟨2, by decide⟩ = f ⟨1, by decide⟩ := by rw [h10]; exact Fin.ext hv
          exact absurd (hinj this) (by decide)
        · have : f ⟨2, by decide⟩ = f ⟨0, by decide⟩ := by rw [h01]; exact Fin.ext hv
          exact absurd (hinj this) (by decide)
        · exact hne ⟨2, by decide⟩ (Fin.ext hv)
      left
      refine ⟨⟨2, by decide⟩, ⟨(f ⟨2, by decide⟩).val - 3, by omega⟩, ?_, ?_⟩
      · exact Fin.ext (by change (f ⟨2, by decide⟩).val = 3 + ((f ⟨2, by decide⟩).val - 3); omega)
      · intro i hi
        fin_cases i
        · exact h0
        · change (f ⟨1, by decide⟩).val < 3; rw [h10]; decide
        · exact (hi rfl).elim
    · have h02 : f ⟨0, by decide⟩ = ⟨2, by decide⟩ := by
        apply Fin.ext
        have hne0 : (f ⟨0, by decide⟩).val ≠ 0 := fun h => h0ne (Fin.ext h)
        have hne1 : (f ⟨0, by decide⟩).val ≠ 1 := fun h => h01 (Fin.ext h)
        change (f ⟨0, by decide⟩).val = 2
        omega
      have h20 : f ⟨2, by decide⟩ = ⟨0, by decide⟩ := by rw [← h02, hinv]
      have h1ge : ¬ (f ⟨1, by decide⟩).val < 3 := by
        intro hlt
        have h1v : (f ⟨1, by decide⟩).val = 0 ∨ (f ⟨1, by decide⟩).val = 1 ∨ (f ⟨1, by decide⟩).val = 2 := by omega
        rcases h1v with hv | hv | hv
        · have : f ⟨1, by decide⟩ = f ⟨2, by decide⟩ := by rw [h20]; exact Fin.ext hv
          exact absurd (hinj this) (by decide)
        · exact hne ⟨1, by decide⟩ (Fin.ext hv)
        · have : f ⟨1, by decide⟩ = f ⟨0, by decide⟩ := by rw [h02]; exact Fin.ext hv
          exact absurd (hinj this) (by decide)
      left
      refine ⟨⟨1, by decide⟩, ⟨(f ⟨1, by decide⟩).val - 3, by omega⟩, ?_, ?_⟩
      · exact Fin.ext (by change (f ⟨1, by decide⟩).val = 3 + ((f ⟨1, by decide⟩).val - 3); omega)
      · intro i hi
        fin_cases i
        · exact h0
        · exact (hi rfl).elim
        · change (f ⟨2, by decide⟩).val < 3; rw [h20]; decide
  · by_cases h1 : (f ⟨1, by decide⟩).val < 3
    · have h12 : f ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
        apply Fin.ext
        have h1ne0 : (f ⟨1, by decide⟩).val ≠ 0 := by
          intro heq
          have : f ⟨1, by decide⟩ = ⟨0, by decide⟩ := Fin.ext heq
          have : f ⟨0, by decide⟩ = ⟨1, by decide⟩ := by rw [← this, hinv]
          rw [this] at h0; exact h0 (by decide)
        have h1ne1 : (f ⟨1, by decide⟩).val ≠ 1 := fun h => hne _ (Fin.ext h)
        change (f ⟨1, by decide⟩).val = 2
        omega
      have h21 : f ⟨2, by decide⟩ = ⟨1, by decide⟩ := by rw [← h12, hinv]
      left
      refine ⟨⟨0, by decide⟩, ⟨(f ⟨0, by decide⟩).val - 3, by omega⟩, ?_, ?_⟩
      · exact Fin.ext (by change (f ⟨0, by decide⟩).val = 3 + ((f ⟨0, by decide⟩).val - 3); omega)
      · intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact h1
        · change (f ⟨2, by decide⟩).val < 3; rw [h21]; decide
    · have h2 : ¬ (f ⟨2, by decide⟩).val < 3 := by
        intro hlt
        have h2ne0 : (f ⟨2, by decide⟩).val ≠ 0 := by
          intro heq
          have : f ⟨2, by decide⟩ = ⟨0, by decide⟩ := Fin.ext heq
          have : f ⟨0, by decide⟩ = ⟨2, by decide⟩ := by rw [← this, hinv]
          rw [this] at h0; exact h0 (by decide)
        have h2ne1 : (f ⟨2, by decide⟩).val ≠ 1 := by
          intro heq
          have : f ⟨2, by decide⟩ = ⟨1, by decide⟩ := Fin.ext heq
          have : f ⟨1, by decide⟩ = ⟨2, by decide⟩ := by rw [← this, hinv]
          rw [this] at h1; exact h1 (by decide)
        have h2ne2 : (f ⟨2, by decide⟩).val ≠ 2 := fun h => hne _ (Fin.ext h)
        omega
      right
      have hge : ∀ i : Fin 3, 3 ≤ (f (Fin.castAdd 3 i)).val := by
        intro i; fin_cases i
        · change 3 ≤ (f ⟨0, by decide⟩).val; omega
        · change 3 ≤ (f ⟨1, by decide⟩).val; omega
        · change 3 ≤ (f ⟨2, by decide⟩).val; omega
      let g : Fin 3 → Fin 3 := fun a => ⟨(f (Fin.castAdd 3 (Fin.rev a))).val - 3, by
        have := (f (Fin.castAdd 3 (Fin.rev a))).isLt; omega⟩
      have hginj : Function.Injective g := by
        intro a b hab
        have hval : (f (Fin.castAdd 3 (Fin.rev a))).val = (f (Fin.castAdd 3 (Fin.rev b))).val := by
          have := congrArg Fin.val hab
          dsimp only [g] at this
          have ha := hge (Fin.rev a)
          have hb := hge (Fin.rev b)
          omega
        have heq := hinj (Fin.ext hval)
        exact Fin.rev_injective (Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val heq))
      refine ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj), fun a => ?_⟩
      apply Fin.ext
      have ha := hge (Fin.rev a)
      simp only [Equiv.ofBijective_apply, g, Fin.natAdd]
      omega

/-- Recoloring of a 6-`B` word for the `(c₁, c₂)` one-through-line pairing. -/
def splitColorWord {k : ℕ} (_C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k) (c₁ c₂ : Fin 3)
    (j : Fin k) : Fin 4 :=
  if h : ∃ a : Fin 6, pos a = j then
    let a := Classical.choose h
    if a = Fin.castAdd 3 c₁ ∨ a = Fin.natAdd 3 c₂ then 1
    else if a.val < 3 then 2 else 3
  else 0

/-- Recoloring of a 6-`B` word for the `(σ, τ)` three-through-line pairing. -/
def threeColorWord {k : ℕ} (_C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k)
    (σ τ : Equiv.Perm (Fin 3)) (j : Fin k) : Fin 4 :=
  if h : ∃ a : Fin 6, pos a = j then
    let a := Classical.choose h
    if ha : a.val < 3 then
      ⟨1 + (σ (Fin.rev ⟨a.val, ha⟩)).val, by omega⟩
    else
      ⟨1 + (τ ⟨a.val - 3, by omega⟩).val, by omega⟩
  else 0

/-- Recoloring of a 4-`B` word (`pos 0` on the left, `pos 1..3` on the right) for the `c₂` through-line. -/
def splitFourBWord {k : ℕ} (_C : Fin k → Fin 2) (pos : Fin 4 ↪o Fin k) (c₂ : Fin 3)
    (j : Fin k) : Fin 4 :=
  if h : ∃ a : Fin 4, pos a = j then
    let a := Classical.choose h
    if a = 0 ∨ a = Fin.succ c₂ then 1 else 3
  else 0

private theorem collapse_splitColorWord {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k)
    (hpos : ∀ j, C j = 1 ↔ j ∈ Set.range pos) (c₁ c₂ : Fin 3) (j : Fin k) :
    (splitColorWord C pos c₁ c₂ j = 0 ↔ C j = 0) := by
  unfold splitColorWord
  by_cases h : ∃ a : Fin 6, pos a = j
  · simp only [h, ↓reduceDIte]
    have hC1 : C j = 1 := (hpos j).mpr h
    rw [hC1]
    split_ifs <;> decide
  · simp only [h, ↓reduceDIte, true_iff]
    have hne : C j ≠ 1 := fun h1 => h ((hpos j).mp h1)
    have hj := (C j).isLt
    exact Fin.ext (by omega)

private theorem collapse_threeColorWord {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k)
    (hpos : ∀ j, C j = 1 ↔ j ∈ Set.range pos) (σ τ : Equiv.Perm (Fin 3)) (j : Fin k) :
    (threeColorWord C pos σ τ j = 0 ↔ C j = 0) := by
  unfold threeColorWord
  by_cases h : ∃ a : Fin 6, pos a = j
  · simp only [h, ↓reduceDIte]
    have hC1 : C j = 1 := (hpos j).mpr h
    rw [hC1]
    split_ifs <;>
    · constructor
      · intro h0; exfalso; have := congrArg Fin.val h0; simp at this
      · intro h0; exfalso; have := congrArg Fin.val h0; simp at this
  · simp only [h, ↓reduceDIte, true_iff]
    have hne : C j ≠ 1 := fun h1 => h ((hpos j).mp h1)
    have hj := (C j).isLt
    exact Fin.ext (by omega)

private theorem splitColorWord_at_pos {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k)
    (c₁ c₂ : Fin 3) (a : Fin 6) :
    splitColorWord C pos c₁ c₂ (pos a) =
      if a = Fin.castAdd 3 c₁ ∨ a = Fin.natAdd 3 c₂ then 1
      else if a.val < 3 then 2 else 3 := by
  unfold splitColorWord
  have h : ∃ b : Fin 6, pos b = pos a := ⟨a, rfl⟩
  simp only [h, ↓reduceDIte]
  have hch : Classical.choose h = a := pos.injective (Classical.choose_spec h)
  simp only [hch]

private theorem threeColorWord_at_pos {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 6 ↪o Fin k)
    (σ τ : Equiv.Perm (Fin 3)) (a : Fin 6) :
    threeColorWord C pos σ τ (pos a) =
      if ha : a.val < 3 then ⟨1 + (σ (Fin.rev ⟨a.val, ha⟩)).val, by omega⟩
      else ⟨1 + (τ ⟨a.val - 3, by omega⟩).val, by omega⟩ := by
  unfold threeColorWord
  have h : ∃ b : Fin 6, pos b = pos a := ⟨a, rfl⟩
  simp only [h, ↓reduceDIte]
  have hch : Classical.choose h = a := pos.injective (Classical.choose_spec h)
  simp only [hch]

private theorem splitFourBWord_at_pos {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 4 ↪o Fin k)
    (c₂ : Fin 3) (a : Fin 4) :
    splitFourBWord C pos c₂ (pos a) = if a = 0 ∨ a = Fin.succ c₂ then 1 else 3 := by
  unfold splitFourBWord
  have h : ∃ b : Fin 4, pos b = pos a := ⟨a, rfl⟩
  simp only [h, ↓reduceDIte]
  have hch : Classical.choose h = a := pos.injective (Classical.choose_spec h)
  simp only [hch]

private theorem collapse_splitFourBWord {k : ℕ} (C : Fin k → Fin 2) (pos : Fin 4 ↪o Fin k)
    (hpos : ∀ j, C j = 1 ↔ j ∈ Set.range pos) (c₂ : Fin 3) (j : Fin k) :
    (splitFourBWord C pos c₂ j = 0 ↔ C j = 0) := by
  unfold splitFourBWord
  by_cases h : ∃ a : Fin 4, pos a = j
  · simp only [h, ↓reduceDIte]
    have hC1 : C j = 1 := (hpos j).mpr h
    rw [hC1]
    split_ifs <;> decide
  · simp only [h, ↓reduceDIte, true_iff]
    have hne : C j ≠ 1 := fun h1 => h ((hpos j).mp h1)
    have hj := (C j).isLt
    exact Fin.ext (by omega)

private theorem splitColorQ_eq_nativeQ_of_zero_iff (q : ℝ) {a b : Fin 4} {c d : Fin 2}
    (h1 : a = 0 ↔ c = 0) (h2 : b = 0 ↔ d = 0) :
    splitColorQ q a b = nativeQ q c d := by
  rcases a with ⟨_ | a', ha⟩ <;> rcases b with ⟨_ | b', hb⟩ <;>
    rcases c with ⟨_ | c', hc⟩ <;> rcases d with ⟨_ | d', hd⟩
  all_goals try (exfalso; simp [Fin.ext_iff] at h1 h2; done)
  · rfl
  · have hd0 : d' = 0 := by omega
    subst hd0; rfl
  · have hc0 : c' = 0 := by omega
    subst hc0; rfl
  · have hc0 : c' = 0 := by omega
    have hd0 : d' = 0 := by omega
    subst hc0; subst hd0; rfl

private theorem nativeQ_eq_factor_mul_threeColorQ (q : ℝ) {a b : Fin 4} {c d : Fin 2}
    (h1 : a = 0 ↔ c = 0) (h2 : b = 0 ↔ d = 0) :
    nativeQ q c d = (if c = 1 ∧ d = 1 then q ^ 4 else 1) * threeColorQ q a b := by
  rcases a with ⟨_ | a', ha⟩ <;> rcases b with ⟨_ | b', hb⟩ <;>
    rcases c with ⟨_ | c', hc⟩ <;> rcases d with ⟨_ | d', hd⟩
  all_goals try (exfalso; simp [Fin.ext_iff] at h1 h2; done)
  · simp [nativeQ, threeColorQ]
  · have hd0 : d' = 0 := by omega
    subst hd0; simp [nativeQ, threeColorQ]
  · have hc0 : c' = 0 := by omega
    subst hc0; simp [nativeQ, threeColorQ]
  · have hc0 : c' = 0 := by omega
    have hd0 : d' = 0 := by omega
    subst hc0; subst hd0; simp [nativeQ, threeColorQ]

private theorem list_sum_map_fintype {α ι : Type} [Fintype ι] (l : List α) (g : ι → α → ℝ) :
    (∑ i : ι, (l.map (g i)).sum) = (l.map fun a => ∑ i : ι, g i a).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [Finset.sum_add_distrib, ih]

private theorem list_mul_sum_map {α : Type} (c : ℝ) (l : List α) (g : α → ℝ) :
    c * (l.map g).sum = (l.map fun a => c * g a).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [mul_add, ih]

private theorem list_add_sum_map {α : Type} (l : List α) (g₁ g₂ : α → ℝ) :
    (l.map g₁).sum + (l.map g₂).sum = (l.map fun a => g₁ a + g₂ a).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- Exact 15-pairing splitting identity for any word with 6 occurrences of `B`:
the native synchronized moment splits identically into the 9 one-through-line `splitColorQ`
moments plus `(1 / 6) ∑_{σ,τ ∈ S_3} K_{στ}(q^4) · threeColorQ` moments. -/
theorem synchronizedMixedMoment_sixB_split {k : ℕ} (q : ℝ) (C : Fin k → Fin 2)
    (pos : Fin 6 ↪o Fin k) (hpos : ∀ j, C j = 1 ↔ j ∈ Set.range pos) :
    synchronizedMixedMoment (nativeQ q) C =
      (∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        synchronizedMixedMoment (splitColorQ q) (splitColorWord C pos c₁ c₂)) +
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        kendallKernel (q ^ 4) σ τ *
          synchronizedMixedMoment (threeColorQ q) (threeColorWord C pos σ τ) := by
  unfold synchronizedMixedMoment
  have h1 : ∀ c₁ : Fin 3,
      (∑ c₂ : Fin 3, ((replicaPairings (List.finRange k)).attach.map fun p =>
        if synchronizedPairMatches p (splitColorWord C pos c₁ c₂) then
          ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
            splitColorQ q (synchronizedPairColour p (splitColorWord C pos c₁ c₂) e.1)
              (synchronizedPairColour p (splitColorWord C pos c₁ c₂) e.2)
        else 0).sum) =
      ((replicaPairings (List.finRange k)).attach.map fun p =>
        ∑ c₂ : Fin 3, if synchronizedPairMatches p (splitColorWord C pos c₁ c₂) then
          ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
            splitColorQ q (synchronizedPairColour p (splitColorWord C pos c₁ c₂) e.1)
              (synchronizedPairColour p (splitColorWord C pos c₁ c₂) e.2)
        else 0).sum := fun c₁ => list_sum_map_fintype _ _
  have h2 : ∀ σ : Equiv.Perm (Fin 3),
      (∑ τ : Equiv.Perm (Fin 3), kendallKernel (q ^ 4) σ τ *
        ((replicaPairings (List.finRange k)).attach.map fun p =>
          if synchronizedPairMatches p (threeColorWord C pos σ τ) then
            ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
              threeColorQ q (synchronizedPairColour p (threeColorWord C pos σ τ) e.1)
                (synchronizedPairColour p (threeColorWord C pos σ τ) e.2)
          else 0).sum) =
      ((replicaPairings (List.finRange k)).attach.map fun p =>
        ∑ τ : Equiv.Perm (Fin 3), kendallKernel (q ^ 4) σ τ *
          if synchronizedPairMatches p (threeColorWord C pos σ τ) then
            ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
              threeColorQ q (synchronizedPairColour p (threeColorWord C pos σ τ) e.1)
                (synchronizedPairColour p (threeColorWord C pos σ τ) e.2)
          else 0).sum := fun σ => by
    simp_rw [list_mul_sum_map]
    exact list_sum_map_fintype _ _
  simp_rw [h1, h2]
  rw [list_sum_map_fintype, list_sum_map_fintype, list_mul_sum_map, list_add_sum_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  -- Rewrite every crossing product using `synchronized_crossing_product_endpoints`
  simp_rw [synchronized_crossing_product_endpoints]
  by_cases hp : synchronizedPairMatches p C
  · rw [if_pos hp]
    -- Helper: matching a recolored word holds iff `p` matches `C` AND the induced `Fin 6` partner matches colors
    have hmatch_iff : ∀ (D : Fin k → Fin 4), (∀ j, D j = 0 ↔ C j = 0) →
        (synchronizedPairMatches p D ↔ ∀ a : Fin 6, D (pairPartner p (pos a)) = D (pos a)) := by
      intro D hD0
      rw [synchronized_pair_matches_iff]
      constructor
      · intro hD a
        have hpa := pairPartner_matches p D ((synchronized_pair_matches_iff p D).mpr hD) (pos a)
        exact hpa
      · intro hDa i
        let x := (p.val.get i).1
        let y := (p.val.get i).2
        have hxy : y = pairPartner p x := by
          have hm := List.get_mem p.val i
          exact ((mem_pairing_iff_pairPartner p x y).mp hm).2.symm
        by_cases hx : C x = 0
        · have hy : C y = 0 := by rw [hxy, pairPartner_matches p C hp x, hx]
          rw [(hD0 x).mpr hx, (hD0 y).mpr hy]
        · have hx1 : C x = 1 := by
            have := (C x).isLt; exact Fin.ext (by omega)
          obtain ⟨a, ha⟩ := (hpos x).mp hx1
          change D x = D y
          rw [hxy, ← ha]
          exact (hDa a).symm
    -- Induced fixed-point-free involution `f : Fin 6 → Fin 6`
    have hf_ex : ∀ a : Fin 6, ∃ b : Fin 6, pos b = pairPartner p (pos a) := fun a => by
      have h1 : C (pairPartner p (pos a)) = 1 := by
        rw [pairPartner_matches p C hp (pos a)]
        exact (hpos (pos a)).mpr ⟨a, rfl⟩
      exact (hpos _).mp h1
    let f : Fin 6 → Fin 6 := fun a => Classical.choose (hf_ex a)
    have hf_spec : ∀ a : Fin 6, pos (f a) = pairPartner p (pos a) := fun a =>
      Classical.choose_spec (hf_ex a)
    have hf_inv : ∀ a : Fin 6, f (f a) = a := fun a =>
      pos.injective (by rw [hf_spec, hf_spec, pairPartner_involutive])
    have hf_ne : ∀ a : Fin 6, f a ≠ a := fun a h =>
      pairPartner_ne p (pos a) (by rw [← hf_spec, h])
    -- Split into the 1-through case and the 3-through case via `fpf_involution_fin6_dichotomy`
    rcases fpf_involution_fin6_dichotomy f hf_inv hf_ne with ⟨c₁, c₂, h12, hlt⟩ | ⟨π, hπ⟩
    · -- Case 1: 1-through pairing `(c₁, c₂)`
      -- All `threeColorWord` terms vanish because `f` has an internal pair in `{0, 1, 2}`
      have hthree_zero : ∀ σ τ : Equiv.Perm (Fin 3),
          ¬ synchronizedPairMatches p (threeColorWord C pos σ τ) := by
        intro σ τ hm
        have hDa := (hmatch_iff _ (collapse_threeColorWord C pos hpos σ τ)).mp hm
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, i₀ ≠ c₁ := by
          fin_cases c₁
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        have hfi : (f (Fin.castAdd 3 i₀)).val < 3 := hlt i₀ hi₀
        have heq := hDa (Fin.castAdd 3 i₀)
        rw [← hf_spec, threeColorWord_at_pos, threeColorWord_at_pos] at heq
        have hlt1 : (Fin.castAdd 3 i₀).val < 3 := i₀.isLt
        simp only [hfi, hlt1, ↓reduceDIte, Fin.mk.injEq, add_right_inj] at heq
        have hsig := σ.injective (Fin.ext heq)
        have hrev := Fin.rev_injective hsig
        have hf_eq : f (Fin.castAdd 3 i₀) = Fin.castAdd 3 i₀ :=
          Fin.ext (congrArg (fun z : Fin 3 => z.val) hrev)
        exact hf_ne _ hf_eq
      have hthree_sum : (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          kendallKernel (q ^ 4) σ τ *
            (if synchronizedPairMatches p (threeColorWord C pos σ τ) then
              ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
                if replicaOrientedCrossing e f_1 then
                  threeColorQ q (threeColorWord C pos σ τ e.1) (threeColorWord C pos σ τ f_1.1)
                else 1
            else 0) = 0 := by
        simp [hthree_zero]
      rw [hthree_sum, add_zero]
      -- Among `(a₁, a₂) : Fin 3 × Fin 3`, `splitColorWord` matches iff `(a₁, a₂) = (c₁, c₂)`
      have hsplit_iff : ∀ a₁ a₂ : Fin 3,
          synchronizedPairMatches p (splitColorWord C pos a₁ a₂) ↔ a₁ = c₁ ∧ a₂ = c₂ := by
        intro a₁ a₂
        rw [hmatch_iff _ (collapse_splitColorWord C pos hpos a₁ a₂)]
        constructor
        · intro hDa
          -- `a₁` has color 1, so `f (castAdd 3 a₁)` must have color 1 (`castAdd 3 a₁` or `natAdd 3 a₂`),
          -- and since `f x ≠ x`, `f (castAdd 3 a₁) = natAdd 3 a₂`!
          have h1 := hDa (Fin.castAdd 3 a₁)
          rw [← hf_spec, splitColorWord_at_pos, splitColorWord_at_pos] at h1
          simp only [true_or, ↓reduceIte] at h1
          have hfa1 : f (Fin.castAdd 3 a₁) = Fin.natAdd 3 a₂ := by
            by_cases hcond : f (Fin.castAdd 3 a₁) = Fin.castAdd 3 a₁ ∨
                f (Fin.castAdd 3 a₁) = Fin.natAdd 3 a₂
            · exact hcond.resolve_left (hf_ne _)
            · rw [if_neg hcond] at h1
              split_ifs at h1 <;> simp at h1
          have ha1 : a₁ = c₁ := by
            by_contra hne1
            have hlt1 := hlt a₁ hne1
            rw [hfa1] at hlt1
            simp only [Fin.natAdd] at hlt1
            omega
          subst ha1
          have ha2 : a₂ = c₂ := by
            have h2 := hfa1.symm.trans h12
            exact Fin.ext (by simpa [Fin.natAdd] using congrArg Fin.val h2)
          exact ⟨rfl, ha2⟩
        · rintro ⟨ha1_eq, ha2_eq⟩ a
          rw [ha1_eq, ha2_eq]
          rw [← hf_spec, splitColorWord_at_pos, splitColorWord_at_pos]
          by_cases ha1 : a = Fin.castAdd 3 c₁
          · subst ha1; rw [h12]; simp
          · by_cases ha2 : a = Fin.natAdd 3 c₂
            · subst ha2
              have h21 : f (Fin.natAdd 3 c₂) = Fin.castAdd 3 c₁ := by rw [← h12, hf_inv]
              rw [h21]; simp
            · have hfa1 : f a ≠ Fin.castAdd 3 c₁ := fun h => ha2 (by rw [← hf_inv a, h, h12])
              have hfa2 : f a ≠ Fin.natAdd 3 c₂ := fun h => ha1 (by rw [← hf_inv a, h, ← h12, hf_inv])
              simp only [ha1, ha2, hfa1, hfa2, or_self, ↓reduceIte]
              by_cases hlt_a : a.val < 3
              · let i : Fin 3 := ⟨a.val, hlt_a⟩
                have hi_eq : a = Fin.castAdd 3 i := Fin.ext rfl
                have hine : i ≠ c₁ := fun h => ha1 (by rw [hi_eq, h])
                have hlt_fa : (f a).val < 3 := by rw [hi_eq]; exact hlt i hine
                simp [hlt_a, hlt_fa]
              · have hge_fa : ¬ (f a).val < 3 := by
                  intro hlt_fa
                  let i : Fin 3 := ⟨(f a).val, hlt_fa⟩
                  have hi_eq : f a = Fin.castAdd 3 i := Fin.ext rfl
                  have hine : i ≠ c₁ := fun h => hfa1 (by rw [hi_eq, h])
                  have hlt_ffa := hlt i hine
                  rw [← hi_eq, hf_inv] at hlt_ffa
                  exact hlt_a hlt_ffa
                simp [hlt_a, hge_fa]
      -- Now evaluate the double sum over `(a₁, a₂)`: only `(c₁, c₂)` survives, with identical crossing weights!
      have hweights : ∀ (e f_1 : Fin k × Fin k),
          splitColorQ q (splitColorWord C pos c₁ c₂ e.1) (splitColorWord C pos c₁ c₂ f_1.1) =
            nativeQ q (C e.1) (C f_1.1) := fun e f_1 =>
        splitColorQ_eq_nativeQ_of_zero_iff q
          (collapse_splitColorWord C pos hpos c₁ c₂ e.1)
          (collapse_splitColorWord C pos hpos c₁ c₂ f_1.1)
      have hterm : ∀ a₁ a₂ : Fin 3,
          (if synchronizedPairMatches p (splitColorWord C pos a₁ a₂) then
            ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
              if replicaOrientedCrossing e f_1 then
                splitColorQ q (splitColorWord C pos a₁ a₂ e.1) (splitColorWord C pos a₁ a₂ f_1.1)
              else 1
          else 0) =
          if a₁ = c₁ ∧ a₂ = c₂ then
            ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
              if replicaOrientedCrossing e f_1 then nativeQ q (C e.1) (C f_1.1) else 1
          else 0 := by
        intro a₁ a₂
        by_cases h : a₁ = c₁ ∧ a₂ = c₂
        · rcases h with ⟨rfl, rfl⟩
          rw [if_pos ((hsplit_iff a₁ a₂).mpr ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩]
          refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun f_1 _ => ?_
          split_ifs
          · exact hweights e f_1
          · rfl
        · rw [if_neg (mt (hsplit_iff a₁ a₂).mp h), if_neg h]
      simp_rw [hterm]
      rw [Finset.sum_eq_single c₁ (fun a₁ _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single c₂ (fun a₂ _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    · -- Case 2: 3-through pairing with bijection `π : Equiv.Perm (Fin 3)`
      -- All 9 `splitColorWord` terms vanish because `{0,1,2}` has two `B_L` positions pairing into `{3,4,5}`
      have hsplit_zero : ∀ c₁ c₂ : Fin 3, ¬ synchronizedPairMatches p (splitColorWord C pos c₁ c₂) := by
        intro c₁ c₂ hm
        have hDa := (hmatch_iff _ (collapse_splitColorWord C pos hpos c₁ c₂)).mp hm
        obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, Fin.rev a₀ ≠ c₁ := by
          fin_cases c₁
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
        have heq := hDa (Fin.castAdd 3 (Fin.rev a₀))
        rw [← hf_spec, hπ a₀, splitColorWord_at_pos, splitColorWord_at_pos] at heq
        have hne1 : Fin.castAdd 3 (Fin.rev a₀) ≠ Fin.castAdd 3 c₁ := fun h =>
          ha₀ (Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h))
        have hne2 : Fin.castAdd 3 (Fin.rev a₀) ≠ Fin.natAdd 3 c₂ := by
          intro h; have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega
        have hlt1 : (Fin.castAdd 3 (Fin.rev a₀)).val < 3 := (Fin.rev a₀).isLt
        have hlt2 : ¬ (Fin.natAdd 3 (π a₀)).val < 3 := by simp [Fin.natAdd]
        simp only [hne1, hne2, or_self, ↓reduceIte, hlt1, hlt2] at heq
        split_ifs at heq <;> simp at heq
      have hsplit_sum : (∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          if synchronizedPairMatches p (splitColorWord C pos c₁ c₂) then
            ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
              if replicaOrientedCrossing e f_1 then
                splitColorQ q (splitColorWord C pos c₁ c₂ e.1) (splitColorWord C pos c₁ c₂ f_1.1)
              else 1
          else 0) = 0 := by
        simp [hsplit_zero]
      rw [hsplit_sum, zero_add]
      -- `threeColorWord C pos σ τ` matches `p` iff `σ = τ * π`
      have hthree_iff : ∀ σ τ : Equiv.Perm (Fin 3),
          synchronizedPairMatches p (threeColorWord C pos σ τ) ↔ σ = τ * π := by
        intro σ τ
        rw [hmatch_iff _ (collapse_threeColorWord C pos hpos σ τ)]
        constructor
        · intro hDa
          ext a
          have heq := hDa (Fin.castAdd 3 (Fin.rev a))
          rw [← hf_spec, hπ a, threeColorWord_at_pos, threeColorWord_at_pos] at heq
          have hlt1 : (Fin.castAdd 3 (Fin.rev a)).val < 3 := (Fin.rev a).isLt
          have hlt2 : ¬ (Fin.natAdd 3 (π a)).val < 3 := by simp [Fin.natAdd]
          simp only [hlt1, hlt2, ↓reduceDIte, Fin.mk.injEq, add_right_inj] at heq
          have h1 : (⟨(Fin.castAdd 3 (Fin.rev a)).val, hlt1⟩ : Fin 3) = Fin.rev a := Fin.ext rfl
          have h2 : (⟨(Fin.natAdd 3 (π a)).val - 3, by simp [Fin.natAdd]⟩ : Fin 3) = π a :=
            Fin.ext (by simp [Fin.natAdd])
          rw [h1, Fin.rev_rev, h2] at heq
          exact heq.symm
        · rintro rfl a
          rw [← hf_spec, threeColorWord_at_pos, threeColorWord_at_pos]
          by_cases ha : a.val < 3
          · let b : Fin 3 := Fin.rev ⟨a.val, ha⟩
            have ha_eq : a = Fin.castAdd 3 (Fin.rev b) := by
              apply Fin.ext; simp [b, Fin.castAdd, Fin.rev_rev]
            have hfa : f a = Fin.natAdd 3 (π b) := by rw [ha_eq, hπ b]
            have hlt_fa : ¬ (f a).val < 3 := by rw [hfa]; simp [Fin.natAdd]
            simp only [ha, hlt_fa, ↓reduceDIte, Fin.mk.injEq, add_right_inj]
            have h2 : (⟨(f a).val - 3, by omega⟩ : Fin 3) = π b := by
              apply Fin.ext; simp only [hfa, Fin.natAdd]; omega
            rw [h2]; rfl
          · let d : Fin 3 := ⟨a.val - 3, by omega⟩
            have ha_eq : a = Fin.natAdd 3 d := Fin.ext (by simp [d, Fin.natAdd]; omega)
            have hfa : f a = Fin.castAdd 3 (Fin.rev (π.symm d)) := by
              have hstep := hπ (π.symm d)
              rw [Equiv.apply_symm_apply] at hstep
              rw [ha_eq, ← hstep, hf_inv]
            have hlt_fa : (f a).val < 3 := by rw [hfa]; exact (Fin.rev (π.symm d)).isLt
            simp only [ha, hlt_fa, ↓reduceDIte, Fin.mk.injEq, add_right_inj]
            have h1 : Fin.rev (⟨(f a).val, hlt_fa⟩ : Fin 3) = π.symm d := by
              have : (⟨(f a).val, hlt_fa⟩ : Fin 3) = Fin.rev (π.symm d) :=
                Fin.ext (by change (f a).val = (Fin.rev (π.symm d)).val; rw [hfa]; rfl)
              rw [this, Fin.rev_rev]
            rw [h1]; simp [d]
      -- Crossing product comparison: for `σ = τ * π`,
      -- `nativeQ product = (q^4)^(permInvCount π) * threeColorQ product`
      have hprod_rel : ∀ τ : Equiv.Perm (Fin 3),
          (∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
            if replicaOrientedCrossing e f_1 then nativeQ q (C e.1) (C f_1.1) else 1) =
          (q ^ 4) ^ permInvCount π *
            (∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
              if replicaOrientedCrossing e f_1 then
                threeColorQ q (threeColorWord C pos (τ * π) τ e.1) (threeColorWord C pos (τ * π) τ f_1.1)
              else 1) := by
        intro τ
        let σ := τ * π
        let D := threeColorWord C pos σ τ
        have hD0 := collapse_threeColorWord C pos hpos σ τ
        -- Factor each `(e, f_1)` term into `(if crossing ∧ C e.1 = 1 ∧ C f_1.1 = 1 then q^4 else 1) * threeColorQ term`
        have hfac : ∀ e f_1 : Fin k × Fin k,
            (if replicaOrientedCrossing e f_1 then nativeQ q (C e.1) (C f_1.1) else 1) =
              (if replicaOrientedCrossing e f_1 ∧ C e.1 = 1 ∧ C f_1.1 = 1 then q ^ 4 else 1) *
              (if replicaOrientedCrossing e f_1 then threeColorQ q (D e.1) (D f_1.1) else 1) := by
          intro e f_1
          by_cases hcr : replicaOrientedCrossing e f_1
          · simp only [hcr, true_and, ↓reduceIte]
            exact nativeQ_eq_factor_mul_threeColorQ q (hD0 e.1) (hD0 f_1.1)
          · simp [hcr]
        simp_rw [hfac, Finset.prod_mul_distrib]
        congr 1
        -- Now compute the `q^4` factor product: the `B`-pairs in `p.val.toFinset` are `{e_a | a : Fin 3}`!
        let emb : Fin 3 → Fin k × Fin k := fun a =>
          (pos (Fin.castAdd 3 (Fin.rev a)), pos (Fin.natAdd 3 (π a)))
        have hemb_mem : ∀ a : Fin 3, emb a ∈ p.val.toFinset := fun a => by
          rw [List.mem_toFinset, mem_pairing_iff_pairPartner]
          refine ⟨pos.strictMono (by simp [Fin.lt_def, Fin.castAdd, Fin.natAdd]; omega), ?_⟩
          rw [← hf_spec, hπ a]
        have hemb_inj : Function.Injective emb := fun a b h => by
          have h1 := pos.injective (congrArg Prod.fst h)
          exact Fin.rev_injective (Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h1))
        have hBpairs : p.val.toFinset.filter (fun e => C e.1 = 1) = Finset.univ.image emb := by
          ext e
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hm, hC1⟩
            obtain ⟨x, hx⟩ := (hpos e.1).mp hC1
            have hlt_e := (mem_pairing_iff_pairPartner p e.1 e.2).mp hm
            have hx_lt : x.val < 3 := by
              by_contra hge
              let d : Fin 3 := ⟨x.val - 3, by omega⟩
              have hx_eq : x = Fin.natAdd 3 d := Fin.ext (by simp [d, Fin.natAdd]; omega)
              have hfx : f x = Fin.castAdd 3 (Fin.rev (π.symm d)) := by
                have hstep := hπ (π.symm d)
                rw [Equiv.apply_symm_apply] at hstep
                rw [hx_eq, ← hstep, hf_inv]
              have he2 : e.2 = pos (f x) := by rw [hf_spec, hx, hlt_e.2]
              have hlt' : pos (Fin.natAdd 3 d) < pos (Fin.castAdd 3 (Fin.rev (π.symm d))) := by
                rw [← hx_eq, hx, ← hfx, ← he2]; exact hlt_e.1
              have hord := pos.strictMono.lt_iff_lt.mp hlt'
              simp [Fin.lt_def, Fin.castAdd, Fin.natAdd] at hord
              omega
            let a : Fin 3 := Fin.rev ⟨x.val, hx_lt⟩
            have hx_eq : x = Fin.castAdd 3 (Fin.rev a) :=
              Fin.ext (by simp [a, Fin.castAdd, Fin.rev_rev])
            refine ⟨a, Prod.ext ?_ ?_⟩
            · dsimp only [emb]; rw [← hx_eq, hx]
            · dsimp only [emb]; rw [← hπ a, hf_spec, ← hx_eq, hx, hlt_e.2]
          · rintro ⟨a, rfl⟩
            exact ⟨List.mem_toFinset.mp (hemb_mem a), (hpos _).mpr ⟨_, rfl⟩⟩
        -- Restrict the double product to `p.val.toFinset.filter (fun e => C e.1 = 1)`
        have hrestrict : (∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
            if replicaOrientedCrossing e f_1 ∧ C e.1 = 1 ∧ C f_1.1 = 1 then q ^ 4 else 1) =
            ∏ e ∈ p.val.toFinset.filter (fun e => C e.1 = 1),
              ∏ f_1 ∈ p.val.toFinset.filter (fun e => C e.1 = 1),
                if replicaOrientedCrossing e f_1 then q ^ 4 else 1 := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun e _ => ?_
          by_cases he : C e.1 = 1
          · rw [if_pos he, Finset.prod_filter]
            refine Finset.prod_congr rfl fun f_1 _ => by
              by_cases hf : C f_1.1 = 1 <;> simp [he, hf]
          · rw [if_neg he]
            exact Finset.prod_eq_one fun f_1 _ => by simp [he]
        rw [hrestrict, hBpairs, Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
        simp_rw [Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
        rw [← Finset.prod_product', Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        -- Show the crossing pair count on `Fin 3 × Fin 3` equals `permInvCount π`
        unfold permInvCount
        have hcr_emb : ∀ a b : Fin 3,
            replicaOrientedCrossing (emb a) (emb b) ↔ b < a ∧ π a < π b := by
          intro a b
          unfold replicaOrientedCrossing emb
          simp only [pos.strictMono.lt_iff_lt, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
          have ha := a.isLt; have hb := b.isLt; have hpa := (π a).isLt; have hpb := (π b).isLt
          have hreva : a.rev.val = 2 - a.val := by rw [Fin.val_rev]; omega
          have hrevb : b.rev.val = 2 - b.val := by rw [Fin.val_rev]; omega
          omega
        refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.univ_product_univ, true_and] at hx ⊢
          exact (hcr_emb x.1 x.2).mp hx
        · intro x _ y _ hxy
          exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(y.2, y.1), by simp only [Finset.mem_filter, Finset.univ_product_univ,
            Finset.mem_univ, true_and]; exact (hcr_emb y.2 y.1).mpr hy, rfl⟩
      -- Sum over `(σ, τ) ∈ S_3 × S_3`: for each `τ`, only `σ = τ * π` survives!
      rw [Finset.sum_comm]
      have hinner : ∀ τ : Equiv.Perm (Fin 3),
          (∑ σ : Equiv.Perm (Fin 3), kendallKernel (q ^ 4) σ τ *
            if synchronizedPairMatches p (threeColorWord C pos σ τ) then
              ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
                if replicaOrientedCrossing e f_1 then
                  threeColorQ q (threeColorWord C pos σ τ e.1) (threeColorWord C pos σ τ f_1.1)
                else 1
            else 0) =
          ∏ e ∈ p.val.toFinset, ∏ f_1 ∈ p.val.toFinset,
            if replicaOrientedCrossing e f_1 then nativeQ q (C e.1) (C f_1.1) else 1 := by
        intro τ
        rw [Finset.sum_eq_single (τ * π)
          (fun σ _ hne => by rw [if_neg (by rw [hthree_iff]; exact hne), mul_zero])
          (fun h => (h (Finset.mem_univ _)).elim)]
        rw [if_pos ((hthree_iff (τ * π) τ).mpr rfl), hprod_rel τ]
        congr 1
        unfold kendallKernel
        rw [_root_.mul_inv_rev, mul_assoc, _root_.inv_mul_cancel, mul_one, permInvCount_inv]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp only [Nat.factorial, nsmul_eq_mul, Nat.cast_mul, Nat.cast_one]
      ring
  · -- If `¬ synchronizedPairMatches p C`, then EVERY recolored word also fails to match `p`!
    rw [if_neg hp]
    have hnot : ∀ (D : Fin k → Fin 4), (∀ j, D j = 0 ↔ C j = 0) → ¬ synchronizedPairMatches p D := by
      intro D hD0 hD
      apply hp
      rw [synchronized_pair_matches_iff] at hD ⊢
      intro i
      have h1 := hD i
      have h0a := hD0 (p.val.get i).1
      have h0b := hD0 (p.val.get i).2
      by_cases ha : C (p.val.get i).1 = 0
      · have hb : C (p.val.get i).2 = 0 := h0b.mp (h1 ▸ h0a.mpr ha)
        rw [ha, hb]
      · have hb : C (p.val.get i).2 ≠ 0 := fun h => ha (h0a.mp (h1.symm ▸ h0b.mpr h))
        have hlt1 := (C (p.val.get i).1).isLt
        have hlt2 := (C (p.val.get i).2).isLt
        exact Fin.ext (by omega)
    have hs0 : ∀ c₁ c₂ : Fin 3, ¬ synchronizedPairMatches p (splitColorWord C pos c₁ c₂) :=
      fun c₁ c₂ => hnot _ (collapse_splitColorWord C pos hpos c₁ c₂)
    have ht0 : ∀ σ τ : Equiv.Perm (Fin 3), ¬ synchronizedPairMatches p (threeColorWord C pos σ τ) :=
      fun σ τ => hnot _ (collapse_threeColorWord C pos hpos σ τ)
    simp [hs0, ht0]

/-- Exact 3-pairing splitting identity for any word with 4 occurrences of `B` (`pos 0` on the left,
`pos 1..3` on the right). -/
theorem synchronizedMixedMoment_fourB_split {k : ℕ} (q : ℝ) (C : Fin k → Fin 2)
    (pos : Fin 4 ↪o Fin k) (hpos : ∀ j, C j = 1 ↔ j ∈ Set.range pos) :
    synchronizedMixedMoment (nativeQ q) C =
      ∑ c₂ : Fin 3, synchronizedMixedMoment (splitColorQ q) (splitFourBWord C pos c₂) := by
  unfold synchronizedMixedMoment
  rw [list_sum_map_fintype]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp_rw [synchronized_crossing_product_endpoints]
  by_cases hp : synchronizedPairMatches p C
  · rw [if_pos hp]
    have hf_ex : ∀ a : Fin 4, ∃ b : Fin 4, pos b = pairPartner p (pos a) := fun a => by
      have h1 : C (pairPartner p (pos a)) = 1 := by
        rw [pairPartner_matches p C hp (pos a)]
        exact (hpos (pos a)).mpr ⟨a, rfl⟩
      exact (hpos _).mp h1
    let f : Fin 4 → Fin 4 := fun a => Classical.choose (hf_ex a)
    have hf_spec : ∀ a : Fin 4, pos (f a) = pairPartner p (pos a) := fun a =>
      Classical.choose_spec (hf_ex a)
    have hf_inv : ∀ a : Fin 4, f (f a) = a := fun a =>
      pos.injective (by rw [hf_spec, hf_spec, pairPartner_involutive])
    have hf_ne : ∀ a : Fin 4, f a ≠ a := fun a h =>
      pairPartner_ne p (pos a) (by rw [← hf_spec, h])
    have hf0_ne : f 0 ≠ 0 := hf_ne 0
    let c₂ : Fin 3 := ⟨(f 0).val - 1, by have := (f 0).isLt; omega⟩
    have hc₂ : f 0 = Fin.succ c₂ := Fin.ext (by simp [c₂]; omega)
    have hmatch_iff : ∀ a₂ : Fin 3,
        synchronizedPairMatches p (splitFourBWord C pos a₂) ↔ a₂ = c₂ := by
      intro a₂
      have hD0 := collapse_splitFourBWord C pos hpos a₂
      rw [synchronized_pair_matches_iff]
      constructor
      · intro hD
        have h0 := pairPartner_matches p _ ((synchronized_pair_matches_iff p _).mpr hD) (pos 0)
        rw [← hf_spec, hc₂, splitFourBWord_at_pos, splitFourBWord_at_pos] at h0
        simp only [true_or, ↓reduceIte] at h0
        by_cases h : Fin.succ c₂ = (0 : Fin 4) ∨ Fin.succ c₂ = Fin.succ a₂
        · exact (Fin.succ_injective _ (h.resolve_left (Fin.succ_ne_zero _))).symm
        · rw [if_neg h] at h0; simp at h0
      · rintro rfl i
        let x := (p.val.get i).1
        let y := (p.val.get i).2
        have hxy : y = pairPartner p x := ((mem_pairing_iff_pairPartner p x y).mp (List.get_mem _ _)).2.symm
        by_cases hx : C x = 0
        · have hy : C y = 0 := by rw [hxy, pairPartner_matches p C hp x, hx]
          rw [(hD0 x).mpr hx, (hD0 y).mpr hy]
        · have hx1 : C x = 1 := Fin.ext (by have := (C x).isLt; omega)
          obtain ⟨a, ha⟩ := (hpos x).mp hx1
          change splitFourBWord C pos c₂ x = splitFourBWord C pos c₂ y
          rw [hxy, ← ha, ← hf_spec, splitFourBWord_at_pos, splitFourBWord_at_pos]
          by_cases ha0 : a = 0
          · subst ha0; rw [hc₂]; simp
          · by_cases hac : a = Fin.succ c₂
            · subst hac
              have : f (Fin.succ c₂) = 0 := by rw [← hc₂, hf_inv]
              rw [this]; simp
            · have hfa0 : f a ≠ 0 := fun h => hac (by rw [← hf_inv a, h, hc₂])
              have hfac : f a ≠ Fin.succ c₂ := fun h => ha0 (by rw [← hf_inv a, h, ← hc₂, hf_inv])
              simp [ha0, hac, hfa0, hfac]
    have hweights : ∀ (e f_1 : Fin k × Fin k),
        splitColorQ q (splitFourBWord C pos c₂ e.1) (splitFourBWord C pos c₂ f_1.1) =
          nativeQ q (C e.1) (C f_1.1) := fun e f_1 =>
      splitColorQ_eq_nativeQ_of_zero_iff q
        (collapse_splitFourBWord C pos hpos c₂ e.1)
        (collapse_splitFourBWord C pos hpos c₂ f_1.1)
    rw [Finset.sum_eq_single c₂
      (fun a₂ _ hne => by rw [if_neg (by rw [hmatch_iff]; exact hne)])
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [if_pos ((hmatch_iff c₂).mpr rfl)]
    refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun f_1 _ => ?_
    split_ifs
    · exact (hweights e f_1).symm
    · rfl
  · rw [if_neg hp]
    refine (Finset.sum_eq_zero fun c₂ _ => ?_).symm
    rw [if_neg]
    intro hD
    apply hp
    have hD0 := collapse_splitFourBWord C pos hpos c₂
    rw [synchronized_pair_matches_iff] at hD ⊢
    intro i
    have h1 := hD i
    by_cases ha : C (p.val.get i).1 = 0
    · have hb : C (p.val.get i).2 = 0 := (hD0 _).mp (h1 ▸ (hD0 _).mpr ha)
      rw [ha, hb]
    · have hb : C (p.val.get i).2 ≠ 0 := fun h => ha ((hD0 _).mp (h1.symm ▸ (hD0 _).mpr h))
      have hlt1 := (C (p.val.get i).1).isLt
      have hlt2 := (C (p.val.get i).2).isLt
      exact Fin.ext (by omega)

/-! #### Exact One-`B` Projection, Nine-Term Cancellation, `η₃` Diagonal Norm, and `T₀` Coercivity -/

/-- Algebra embedding `SynchronizedAlgebra 2 →ₐ[ℝ] SynchronizedAlgebra 4` mapping `A ↦ A` (`0 ↦ 0`)
and `B ↦ B_T` (`1 ↦ 1`). -/
def embedNat : SynchronizedAlgebra 2 →ₐ[ℝ] SynchronizedAlgebra 4 :=
  FreeAlgebra.lift ℝ (fun i : Fin 2 => FreeAlgebra.ι ℝ (Fin.castLE (by decide) i))

theorem embedNat_ι (i : Fin 2) :
    embedNat (FreeAlgebra.ι ℝ i) = FreeAlgebra.ι ℝ (Fin.castLE (by decide) i) :=
  FreeAlgebra.lift_ι_apply _ _

theorem embedNat_star (p : SynchronizedAlgebra 2) : embedNat (star p) = star (embedNat p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp [FreeAlgebra.star_algebraMap]
  | grade1 i => simp [embedNat_ι]
  | mul a b ha hb => simp [StarMul.star_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem embedNat_word (l : List (Fin 2)) :
    embedNat (synchronizedPolynomialWord l) =
      synchronizedPolynomialWord (l.map (Fin.castLE (by decide))) := by
  induction l with
  | nil => simp [synchronizedPolynomialWord]
  | cons a t iht =>
    simp only [synchronizedPolynomialWord, List.map_cons, List.prod_cons, map_mul, embedNat_ι]
    rw [← synchronizedPolynomialWord, iht, synchronizedPolynomialWord]

theorem embedNat_qHermiteAlg (q : ℝ) :
    ∀ n : ℕ, embedNat (qHermiteAlg (c := 2) q n) = qHermiteAlg (c := 4) q n
  | 0 => by simp [qHermiteAlg]
  | 1 => by simp [qHermiteAlg, genA, embedNat_ι]
  | n + 2 => by
    simp only [qHermiteAlg, map_sub, map_mul, map_smul, embedNat_qHermiteAlg q (n + 1),
      embedNat_qHermiteAlg q n, genA, embedNat_ι]
    rfl

theorem embedNat_wick1BAlg (q : ℝ) :
    ∀ m n : ℕ, embedNat (wick1BAlg (c := 2) q 1 m n) = wick1BAlg (c := 4) q 1 m n
  | m, 0 => by simp [wick1BAlg, embedNat_qHermiteAlg, embedNat_ι]
  | 0, 1 => by simp [wick1BAlg, embedNat_qHermiteAlg, genA, embedNat_ι]
  | m + 1, 1 => by
    conv_lhs => rw [wick1BAlg]
    conv_rhs => rw [wick1BAlg]
    simp only [map_sub, map_mul, map_smul, embedNat_wick1BAlg q (m + 1) 0,
      embedNat_wick1BAlg q m 0, genA, embedNat_ι]
    rfl
  | 0, n + 2 => by
    conv_lhs => rw [wick1BAlg]
    conv_rhs => rw [wick1BAlg]
    simp only [map_sub, map_mul, map_smul, embedNat_wick1BAlg q 0 (n + 1),
      embedNat_wick1BAlg q 0 n, genA, embedNat_ι]
    rfl
  | m + 1, n + 2 => by
    conv_lhs => rw [wick1BAlg]
    conv_rhs => rw [wick1BAlg]
    simp only [map_sub, map_mul, map_smul, embedNat_wick1BAlg q (m + 1) (n + 1),
      embedNat_wick1BAlg q (m + 1) n, embedNat_wick1BAlg q m (n + 1), genA, embedNat_ι]
    rfl

theorem embedNat_contractWick1BList (q : ℝ) (L : List (ℝ × ℕ × ℕ)) :
    embedNat (contractWick1BList (c := 2) q 1 L) = contractWick1BList (c := 4) q 1 L := by
  induction L with
  | nil => simp [contractWick1BList]
  | cons hd tl ih =>
    rcases hd with ⟨α, m, n⟩
    simp only [contractWick1BList, map_add, map_smul, embedNat_wick1BAlg, ih]

theorem colorFree_embedNat {col : Fin 4} (h0 : col ≠ 0) (h1 : col ≠ 1) (p : SynchronizedAlgebra 2) :
    colorFree col (embedNat p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact colorFree_algebraMap col r
  | grade1 i =>
    rw [embedNat_ι]
    refine colorFree_ι ?_
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  | mul a b ha hb => rw [map_mul]; exact colorFree_mul ha hb
  | add a b ha hb => rw [map_add]; exact colorFree_add ha hb

theorem synchronizedTrace_splitColorQ_embedNat (q : ℝ) (p : SynchronizedAlgebra 2) :
    synchronizedTrace (splitColorQ q) (embedNat p) = synchronizedTrace (nativeQ q) p := by
  let e : SynchronizedAlgebra 2 ≃ₐ[ℝ] ℝ[FreeMonoid (Fin 2)] := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply p]
  induction e p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single w r =>
    have hsw : e.symm (MonoidAlgebra.single w r) = r • synchronizedPolynomialWord (FreeMonoid.toList w) := by
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra 2) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single w r) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]; rfl
    rw [hsw, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [embedNat_word, synchronized_trace_word, synchronized_trace_word]
    let l := FreeMonoid.toList w
    let l' := l.map (Fin.castLE (by decide : 2 ≤ 4))
    have hlen : l'.length = l.length := List.length_map _
    have hmom_emb : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (C₁ : Fin m₁ → Fin 4) (C₂ : Fin m₂ → Fin 2),
        (∀ i : Fin m₁, C₁ i = Fin.castLE (by decide) (C₂ (i.cast hm))) →
        synchronizedMixedMoment (splitColorQ q) C₁ = synchronizedMixedMoment (nativeQ q) C₂ := by
      intro m₁ m₂ hm C₁ C₂ hC
      subst hm
      unfold synchronizedMixedMoment
      congr 1
      refine List.map_congr_left fun pr _ => ?_
      simp_rw [synchronized_crossing_product_endpoints]
      have hinj : Function.Injective (Fin.castLE (by decide : 2 ≤ 4)) := fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)
      have hmatch : synchronizedPairMatches pr C₁ ↔ synchronizedPairMatches pr C₂ := by
        simp only [synchronized_pair_matches_iff]
        refine forall_congr' fun i => ?_
        rw [hC (pr.val.get i).1, hC (pr.val.get i).2]
        exact hinj.eq_iff
      by_cases hm' : synchronizedPairMatches pr C₂
      · rw [if_pos (hmatch.mpr hm'), if_pos hm']
        refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun f _ => ?_
        split_ifs
        · rw [hC e.1, hC f.1]
          refine splitColorQ_eq_nativeQ_of_zero_iff q ?_ ?_ <;>
          · constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
        · rfl
      · rw [if_neg (mt hmatch.mp hm'), if_neg hm']
    exact hmom_emb hlen l'.get l.get fun i => by simp [l']

/-- Monomial cubic list `A^{a₀} col₀ A^{a₁} col₁ A^{a₂} col₂ A^{a₃}`. -/
def monoCubicList {c : ℕ} [NeZero c] (col₀ col₁ col₂ : Fin c) (a : Fin 4 → ℕ) : List (Fin c) :=
  List.replicate (a 0) 0 ++ [col₀] ++ List.replicate (a 1) 0 ++ [col₁] ++
    List.replicate (a 2) 0 ++ [col₂] ++ List.replicate (a 3) 0

private theorem getElem_replicate_append_cons {α : Type*} (a : α) (m : ℕ) (z : α) (r : List α)
    (idx : ℕ) (hidx : idx < (List.replicate m a ++ z :: r).length) :
    (List.replicate m a ++ z :: r)[idx]'hidx =
      if h1 : idx < m then a
      else if h2 : idx = m then z
      else r[idx - m - 1]'(by simp at hidx; omega) := by
  by_cases h1 : idx < m
  · rw [dif_pos h1, List.getElem_append_left (by simp [h1]), List.getElem_replicate]
  · rw [dif_neg h1, List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h2 : idx = m
    · subst h2; simp
    · rw [dif_neg h2]
      have hpos : idx - m = (idx - m - 1) + 1 := by omega
      have hlt1 : idx - m < (z :: r).length := by simp at hidx ⊢; omega
      have hlt2 : (idx - m - 1) + 1 < (z :: r).length := by simp at hidx ⊢; omega
      have hstep : (z :: r)[idx - m]'hlt1 = (z :: r)[(idx - m - 1) + 1]'hlt2 := by congr 1
      exact hstep

private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {j : ℕ} (hj : j < l₁.length) : l₁[j]'hj = l₂[j]'(h ▸ hj) := by
  subst h; rfl

theorem synchronizedPolynomialWord_monoCubicList {c : ℕ} [NeZero c] (col₀ col₁ col₂ : Fin c)
    (a : Fin 4 → ℕ) :
    synchronizedPolynomialWord (monoCubicList col₀ col₁ col₂ a) =
      genA ^ (a 0) * FreeAlgebra.ι ℝ col₀ * genA ^ (a 1) * FreeAlgebra.ι ℝ col₁ *
        genA ^ (a 2) * FreeAlgebra.ι ℝ col₂ * genA ^ (a 3) := by
  have hrep : ∀ n : ℕ, synchronizedPolynomialWord (List.replicate n (0 : Fin c)) = genA ^ n := by
    intro n
    induction n with
    | zero => simp [synchronizedPolynomialWord]
    | succ k ihk =>
      simp only [List.replicate_succ, synchronizedPolynomialWord, List.map_cons, List.prod_cons,
        pow_succ']
      rw [← synchronizedPolynomialWord, ihk]
  have happ : ∀ l₁ l₂ : List (Fin c),
      synchronizedPolynomialWord (l₁ ++ l₂) =
        synchronizedPolynomialWord l₁ * synchronizedPolynomialWord l₂ := by
    intro l₁ l₂; simp [synchronizedPolynomialWord]
  rw [monoCubicList, happ, happ, happ, happ, happ, happ, hrep, hrep, hrep, hrep]
  simp only [synchronizedPolynomialWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

theorem star_synchronizedPolynomialWord {c : ℕ} (l : List (Fin c)) :
    star (synchronizedPolynomialWord l) = synchronizedPolynomialWord l.reverse := by
  induction l with
  | nil => simp [synchronizedPolynomialWord]
  | cons a t iht =>
    simp only [synchronizedPolynomialWord, List.map_cons, List.prod_cons, StarMul.star_mul,
      FreeAlgebra.star_ι, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    rw [← synchronizedPolynomialWord, iht, synchronizedPolynomialWord]

set_option maxHeartbeats 600000 in
/-- Monomial cubic 15-pairing splitting identity in `SynchronizedAlgebra`. -/
theorem synchronizedTrace_monoCubic_split (q : ℝ) (a b : Fin 4 → ℕ) :
    synchronizedTrace (nativeQ q)
      (star (synchronizedPolynomialWord (monoCubicList (c := 2) 1 1 1 a)) *
        synchronizedPolynomialWord (monoCubicList (c := 2) 1 1 1 b)) =
    (∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
      synchronizedTrace (splitColorQ q)
        (star (synchronizedPolynomialWord (monoCubicList (c := 4)
            (if c₁ = 0 then 1 else 2) (if c₁ = 1 then 1 else 2) (if c₁ = 2 then 1 else 2) a)) *
          synchronizedPolynomialWord (monoCubicList (c := 4)
            (if c₂ = 0 then 1 else 3) (if c₂ = 1 then 1 else 3) (if c₂ = 2 then 1 else 3) b))) +
    (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
      kendallKernel (q ^ 4) σ τ *
        synchronizedTrace (threeColorQ q)
          (star (synchronizedPolynomialWord (monoCubicList (c := 4)
              ⟨1 + (σ 0).val, by omega⟩ ⟨1 + (σ 1).val, by omega⟩ ⟨1 + (σ 2).val, by omega⟩ a)) *
            synchronizedPolynomialWord (monoCubicList (c := 4)
              ⟨1 + (τ 0).val, by omega⟩ ⟨1 + (τ 1).val, by omega⟩ ⟨1 + (τ 2).val, by omega⟩ b)) := by
  -- Helper: list of a concatenation `l₁.reverse ++ l₂` for ANY 6 matter colors
  let mkList {c : ℕ} [NeZero c] (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c) : List (Fin c) :=
    (monoCubicList x₀ x₁ x₂ a).reverse ++ monoCubicList y₀ y₁ y₂ b
  have hmkWord : ∀ {c : ℕ} [NeZero c] (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c),
      star (synchronizedPolynomialWord (monoCubicList x₀ x₁ x₂ a)) *
        synchronizedPolynomialWord (monoCubicList y₀ y₁ y₂ b) =
      synchronizedPolynomialWord (mkList x₀ x₁ x₂ y₀ y₁ y₂) := by
    intro c _ x₀ x₁ x₂ y₀ y₁ y₂
    rw [star_synchronizedPolynomialWord]
    simp [mkList, synchronizedPolynomialWord]
  simp_rw [hmkWord, synchronized_trace_word]
  -- Explicit formula for `mkList` as 7 replicate-0 blocks separated by 6 singletons `[x₂], [x₁], [x₀], [y₀], [y₁], [y₂]`
  have hmk_eq : ∀ {c : ℕ} [NeZero c] (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c),
      mkList x₀ x₁ x₂ y₀ y₁ y₂ =
        List.replicate (a 3) 0 ++ [x₂] ++ List.replicate (a 2) 0 ++ [x₁] ++
        List.replicate (a 1) 0 ++ [x₀] ++ List.replicate (a 0 + b 0) 0 ++
        [y₀] ++ List.replicate (b 1) 0 ++ [y₁] ++ List.replicate (b 2) 0 ++
        [y₂] ++ List.replicate (b 3) 0 := by
    intro c _ x₀ x₁ x₂ y₀ y₁ y₂
    simp only [mkList, monoCubicList, List.reverse_append, List.reverse_replicate,
      List.reverse_singleton, List.append_assoc, List.replicate_add]
  -- Length of `mkList` is independent of the colors!
  let L : ℕ := a 3 + 1 + a 2 + 1 + a 1 + 1 + (a 0 + b 0) + 1 + b 1 + 1 + b 2 + 1 + b 3
  have hlen : ∀ {c : ℕ} [NeZero c] (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c),
      (mkList x₀ x₁ x₂ y₀ y₁ y₂).length = L := by
    intro c _ x₀ x₁ x₂ y₀ y₁ y₂
    rw [hmk_eq]; simp [L]; omega
  -- Explicit lookup lemma for `mkList` at any index `j < L`
  let p0 : ℕ := a 3
  let p1 : ℕ := a 3 + 1 + a 2
  let p2 : ℕ := a 3 + 1 + a 2 + 1 + a 1
  let p3 : ℕ := a 3 + 1 + a 2 + 1 + a 1 + 1 + (a 0 + b 0)
  let p4 : ℕ := a 3 + 1 + a 2 + 1 + a 1 + 1 + (a 0 + b 0) + 1 + b 1
  let p5 : ℕ := a 3 + 1 + a 2 + 1 + a 1 + 1 + (a 0 + b 0) + 1 + b 1 + 1 + b 2
  have hget : ∀ {c : ℕ} [NeZero c] (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c) (j : ℕ) (hj : j < (mkList x₀ x₁ x₂ y₀ y₁ y₂).length),
      (mkList x₀ x₁ x₂ y₀ y₁ y₂)[j]'hj =
        if j = p0 then x₂
        else if j = p1 then x₁
        else if j = p2 then x₀
        else if j = p3 then y₀
        else if j = p4 then y₁
        else if j = p5 then y₂
        else 0 := by
    intro c _ x₀ x₁ x₂ y₀ y₁ y₂ j hj
    have hform : mkList x₀ x₁ x₂ y₀ y₁ y₂ =
        List.replicate (a 3) (0 : Fin c) ++ x₂ ::
        (List.replicate (a 2) (0 : Fin c) ++ x₁ ::
        (List.replicate (a 1) (0 : Fin c) ++ x₀ ::
        (List.replicate (a 0 + b 0) (0 : Fin c) ++ y₀ ::
        (List.replicate (b 1) (0 : Fin c) ++ y₁ ::
        (List.replicate (b 2) (0 : Fin c) ++ y₂ :: List.replicate (b 3) (0 : Fin c)))))) := by
      rw [hmk_eq]; simp [List.append_assoc]
    rw [list_getElem_eq_of_eq hform hj, getElem_replicate_append_cons]
    by_cases h0l : j < a 3
    · rw [dif_pos h0l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
    · rw [dif_neg h0l]
      by_cases h0e : j = a 3
      · rw [dif_pos h0e]; simp only [p0]; rw [if_pos h0e]
      · rw [dif_neg h0e, getElem_replicate_append_cons]
        by_cases h1l : j - a 3 - 1 < a 2
        · rw [dif_pos h1l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
        · rw [dif_neg h1l]
          by_cases h1e : j - a 3 - 1 = a 2
          · rw [dif_pos h1e]; simp only [p0, p1]; rw [if_neg (by omega), if_pos (by omega)]
          · rw [dif_neg h1e, getElem_replicate_append_cons]
            by_cases h2l : j - a 3 - 1 - a 2 - 1 < a 1
            · rw [dif_pos h2l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
            · rw [dif_neg h2l]
              by_cases h2e : j - a 3 - 1 - a 2 - 1 = a 1
              · rw [dif_pos h2e]; simp only [p0, p1, p2]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              · rw [dif_neg h2e, getElem_replicate_append_cons]
                by_cases h3l : j - a 3 - 1 - a 2 - 1 - a 1 - 1 < a 0 + b 0
                · rw [dif_pos h3l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
                · rw [dif_neg h3l]
                  by_cases h3e : j - a 3 - 1 - a 2 - 1 - a 1 - 1 = a 0 + b 0
                  · rw [dif_pos h3e]; simp only [p0, p1, p2, p3]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                  · rw [dif_neg h3e, getElem_replicate_append_cons]
                    by_cases h4l : j - a 3 - 1 - a 2 - 1 - a 1 - 1 - (a 0 + b 0) - 1 < b 1
                    · rw [dif_pos h4l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
                    · rw [dif_neg h4l]
                      by_cases h4e : j - a 3 - 1 - a 2 - 1 - a 1 - 1 - (a 0 + b 0) - 1 = b 1
                      · rw [dif_pos h4e]; simp only [p0, p1, p2, p3, p4]
                        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                      · rw [dif_neg h4e, getElem_replicate_append_cons]
                        by_cases h5l : j - a 3 - 1 - a 2 - 1 - a 1 - 1 - (a 0 + b 0) - 1 - b 1 - 1 < b 2
                        · rw [dif_pos h5l]; simp only [p0, p1, p2, p3, p4, p5]; split_ifs <;> omega
                        · rw [dif_neg h5l]
                          by_cases h5e : j - a 3 - 1 - a 2 - 1 - a 1 - 1 - (a 0 + b 0) - 1 - b 1 - 1 = b 2
                          · rw [dif_pos h5e]; simp only [p0, p1, p2, p3, p4, p5]
                            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                              if_neg (by omega), if_pos (by omega)]
                          · rw [dif_neg h5e, List.getElem_replicate]
                            simp only [p0, p1, p2, p3, p4, p5]
                            split_ifs <;> omega
  -- Helper: transport `synchronizedMixedMoment` across equal list lengths
  have hmom_congr : ∀ {c : ℕ} {m₁ m₂ : ℕ} (hm : m₁ = m₂) (Q : Fin c → Fin c → ℝ)
      (C₁ : Fin m₁ → Fin c) (C₂ : Fin m₂ → Fin c),
      (∀ i : Fin m₁, C₁ i = C₂ (i.cast hm)) →
      synchronizedMixedMoment Q C₁ = synchronizedMixedMoment Q C₂ := by
    intro c m₁ m₂ hm Q C₁ C₂ hC
    subst hm
    have hfun : C₁ = C₂ := funext fun i => by simpa using hC i
    rw [hfun]
  -- Define `pos : Fin 6 ↪o Fin (mkList 1 1 1 1 1 1).length`
  let lNat := mkList (c := 2) 1 1 1 1 1 1
  have hlNat : lNat.length = L := hlen 1 1 1 1 1 1
  let posFn : Fin 6 → Fin lNat.length
    | ⟨0, _⟩ => ⟨p0, by rw [hlNat]; dsimp [p0, L]; omega⟩
    | ⟨1, _⟩ => ⟨p1, by rw [hlNat]; dsimp [p1, L]; omega⟩
    | ⟨2, _⟩ => ⟨p2, by rw [hlNat]; dsimp [p2, L]; omega⟩
    | ⟨3, _⟩ => ⟨p3, by rw [hlNat]; dsimp [p3, L]; omega⟩
    | ⟨4, _⟩ => ⟨p4, by rw [hlNat]; dsimp [p4, L]; omega⟩
    | ⟨5, _⟩ => ⟨p5, by rw [hlNat]; dsimp [p5, L]; omega⟩
  have hpos_mono : StrictMono posFn := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> exact Fin.mk_lt_mk.mpr (by dsimp only [posFn, p0, p1, p2, p3, p4, p5]; omega)
  let pos : Fin 6 ↪o Fin lNat.length := OrderEmbedding.ofStrictMono posFn hpos_mono
  have hpos_iff : ∀ j : Fin lNat.length, lNat.get j = 1 ↔ j ∈ Set.range pos := by
    intro j
    rw [List.get_eq_getElem, hget]
    constructor
    · intro h1
      by_cases h0 : j.val = p0
      · exact ⟨⟨0, by decide⟩, Fin.ext h0.symm⟩
      · by_cases h1' : j.val = p1
        · exact ⟨⟨1, by decide⟩, Fin.ext h1'.symm⟩
        · by_cases h2 : j.val = p2
          · exact ⟨⟨2, by decide⟩, Fin.ext h2.symm⟩
          · by_cases h3 : j.val = p3
            · exact ⟨⟨3, by decide⟩, Fin.ext h3.symm⟩
            · by_cases h4 : j.val = p4
              · exact ⟨⟨4, by decide⟩, Fin.ext h4.symm⟩
              · by_cases h5 : j.val = p5
                · exact ⟨⟨5, by decide⟩, Fin.ext h5.symm⟩
                · simp [h0, h1', h2, h3, h4, h5] at h1
    · rintro ⟨i, hi⟩
      have hv : (posFn i).val = j.val := congrArg Fin.val hi
      rw [← hv]
      fin_cases i
      · dsimp only [posFn]; rw [if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p1]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p2]; omega), if_neg (by dsimp only [p1, p2]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p3]; omega), if_neg (by dsimp only [p1, p3]; omega),
          if_neg (by dsimp only [p2, p3]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p4]; omega), if_neg (by dsimp only [p1, p4]; omega),
          if_neg (by dsimp only [p2, p4]; omega), if_neg (by dsimp only [p3, p4]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p5]; omega), if_neg (by dsimp only [p1, p5]; omega),
          if_neg (by dsimp only [p2, p5]; omega), if_neg (by dsimp only [p3, p5]; omega),
          if_neg (by dsimp only [p4, p5]; omega), if_pos rfl]
  -- Apply `synchronizedMixedMoment_sixB_split` to `lNat.get`
  rw [synchronizedMixedMoment_sixB_split q lNat.get pos hpos_iff]
  congr 1
  · refine Fintype.sum_equiv Fin.revPerm _ _ fun c₁ => Finset.sum_congr rfl fun c₂ _ => ?_
    refine hmom_congr (hlNat.trans (hlen _ _ _ _ _ _).symm) _ _ _ fun j => ?_
    rw [List.get_eq_getElem, hget]; simp only [Fin.val_cast]
    by_cases h0 : j.val = p0
    · rw [if_pos h0]
      have hj : j = pos ⟨0, by decide⟩ := Fin.ext h0
      rw [hj, splitColorWord_at_pos]
      fin_cases c₁ <;> fin_cases c₂ <;> decide
    · by_cases h1' : j.val = p1
      · rw [if_neg h0, if_pos h1']
        have hj : j = pos ⟨1, by decide⟩ := Fin.ext h1'
        rw [hj, splitColorWord_at_pos]
        fin_cases c₁ <;> fin_cases c₂ <;> decide
      · by_cases h2 : j.val = p2
        · rw [if_neg h0, if_neg h1', if_pos h2]
          have hj : j = pos ⟨2, by decide⟩ := Fin.ext h2
          rw [hj, splitColorWord_at_pos]
          fin_cases c₁ <;> fin_cases c₂ <;> decide
        · by_cases h3 : j.val = p3
          · rw [if_neg h0, if_neg h1', if_neg h2, if_pos h3]
            have hj : j = pos ⟨3, by decide⟩ := Fin.ext h3
            rw [hj, splitColorWord_at_pos]
            fin_cases c₁ <;> fin_cases c₂ <;> decide
          · by_cases h4 : j.val = p4
            · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_pos h4]
              have hj : j = pos ⟨4, by decide⟩ := Fin.ext h4
              rw [hj, splitColorWord_at_pos]
              fin_cases c₁ <;> fin_cases c₂ <;> decide
            · by_cases h5 : j.val = p5
              · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                have hj : j = pos ⟨5, by decide⟩ := Fin.ext h5
                rw [hj, splitColorWord_at_pos]
                fin_cases c₁ <;> fin_cases c₂ <;> decide
              · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                unfold splitColorWord
                rw [dif_neg]
                rintro ⟨i, hi⟩
                have hv : (posFn i).val = j.val := congrArg Fin.val hi
                fin_cases i <;> (dsimp only [posFn] at hv; omega)
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    refine hmom_congr (hlNat.trans (hlen _ _ _ _ _ _).symm) _ _ _ fun j => ?_
    rw [List.get_eq_getElem, hget]; simp only [Fin.val_cast]
    by_cases h0 : j.val = p0
    · rw [if_pos h0]
      have hj : j = pos ⟨0, by decide⟩ := Fin.ext h0
      rw [hj, threeColorWord_at_pos]; rfl
    · by_cases h1' : j.val = p1
      · rw [if_neg h0, if_pos h1']
        have hj : j = pos ⟨1, by decide⟩ := Fin.ext h1'
        rw [hj, threeColorWord_at_pos]; rfl
      · by_cases h2 : j.val = p2
        · rw [if_neg h0, if_neg h1', if_pos h2]
          have hj : j = pos ⟨2, by decide⟩ := Fin.ext h2
          rw [hj, threeColorWord_at_pos]; rfl
        · by_cases h3 : j.val = p3
          · rw [if_neg h0, if_neg h1', if_neg h2, if_pos h3]
            have hj : j = pos ⟨3, by decide⟩ := Fin.ext h3
            rw [hj, threeColorWord_at_pos]; rfl
          · by_cases h4 : j.val = p4
            · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_pos h4]
              have hj : j = pos ⟨4, by decide⟩ := Fin.ext h4
              rw [hj, threeColorWord_at_pos]; rfl
            · by_cases h5 : j.val = p5
              · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                have hj : j = pos ⟨5, by decide⟩ := Fin.ext h5
                rw [hj, threeColorWord_at_pos]; rfl
              · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                unfold threeColorWord
                rw [dif_neg]
                rintro ⟨i, hi⟩
                have hv : (posFn i).val = j.val := congrArg Fin.val hi
                fin_cases i <;> (dsimp only [posFn] at hv; omega)

/-- Monomial 1-`B` vs cubic 3-pairing splitting identity in `SynchronizedAlgebra`. -/
theorem synchronizedTrace_monoOneB_cubic_split (q : ℝ) (l₀ l₁ : ℕ) (b : Fin 4 → ℕ) :
    synchronizedTrace (nativeQ q)
      (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 2) * genA ^ l₁) *
        synchronizedPolynomialWord (monoCubicList (c := 2) 1 1 1 b)) =
    ∑ c₂ : Fin 3,
      synchronizedTrace (splitColorQ q)
        (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 4) * genA ^ l₁) *
          synchronizedPolynomialWord (monoCubicList (c := 4)
            (if c₂ = 0 then 1 else 3) (if c₂ = 1 then 1 else 3) (if c₂ = 2 then 1 else 3) b)) := by
  let oneBList {c : ℕ} [NeZero c] (x : Fin c) : List (Fin c) :=
    List.replicate l₀ 0 ++ [x] ++ List.replicate l₁ 0
  have honeB : ∀ {c : ℕ} [NeZero c] (x : Fin c),
      genA ^ l₀ * FreeAlgebra.ι ℝ x * genA ^ l₁ = synchronizedPolynomialWord (oneBList x) := by
    intro c _ x
    have hrep : ∀ n : ℕ, synchronizedPolynomialWord (List.replicate n (0 : Fin c)) = genA ^ n := by
      intro n
      induction n with
      | zero => simp [synchronizedPolynomialWord]
      | succ k ihk =>
        simp only [List.replicate_succ, synchronizedPolynomialWord, List.map_cons, List.prod_cons, pow_succ']
        rw [← synchronizedPolynomialWord, ihk]
    have happ : ∀ l₁ l₂ : List (Fin c),
        synchronizedPolynomialWord (l₁ ++ l₂) =
          synchronizedPolynomialWord l₁ * synchronizedPolynomialWord l₂ := by
      intro l₁ l₂; simp [synchronizedPolynomialWord]
    rw [show oneBList x = List.replicate l₀ (0 : Fin c) ++ [x] ++ List.replicate l₁ (0 : Fin c) from rfl,
      happ, happ, hrep, hrep]
    simp only [synchronizedPolynomialWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  let mkList {c : ℕ} [NeZero c] (x y₀ y₁ y₂ : Fin c) : List (Fin c) :=
    (oneBList x).reverse ++ monoCubicList y₀ y₁ y₂ b
  have hmkWord : ∀ {c : ℕ} [NeZero c] (x y₀ y₁ y₂ : Fin c),
      star (genA ^ l₀ * FreeAlgebra.ι ℝ x * genA ^ l₁) *
        synchronizedPolynomialWord (monoCubicList y₀ y₁ y₂ b) =
      synchronizedPolynomialWord (mkList x y₀ y₁ y₂) := by
    intro c _ x y₀ y₁ y₂
    rw [honeB x, star_synchronizedPolynomialWord]
    simp [mkList, synchronizedPolynomialWord]
  simp_rw [hmkWord, synchronized_trace_word]
  have hmk_eq : ∀ {c : ℕ} [NeZero c] (x y₀ y₁ y₂ : Fin c),
      mkList x y₀ y₁ y₂ =
        List.replicate l₁ 0 ++ [x] ++ List.replicate (l₀ + b 0) 0 ++
        [y₀] ++ List.replicate (b 1) 0 ++ [y₁] ++ List.replicate (b 2) 0 ++
        [y₂] ++ List.replicate (b 3) 0 := by
    intro c _ x y₀ y₁ y₂
    simp only [mkList, oneBList, monoCubicList, List.reverse_append, List.reverse_replicate,
      List.reverse_singleton, List.append_assoc, List.replicate_add]
  let L : ℕ := l₁ + 1 + (l₀ + b 0) + 1 + b 1 + 1 + b 2 + 1 + b 3
  have hlen : ∀ {c : ℕ} [NeZero c] (x y₀ y₁ y₂ : Fin c), (mkList x y₀ y₁ y₂).length = L := by
    intro c _ x y₀ y₁ y₂; rw [hmk_eq]; simp [L]; omega
  let p0 : ℕ := l₁
  let p1 : ℕ := l₁ + 1 + (l₀ + b 0)
  let p2 : ℕ := l₁ + 1 + (l₀ + b 0) + 1 + b 1
  let p3 : ℕ := l₁ + 1 + (l₀ + b 0) + 1 + b 1 + 1 + b 2
  have hget : ∀ {c : ℕ} [NeZero c] (x y₀ y₁ y₂ : Fin c) (j : ℕ) (hj : j < (mkList x y₀ y₁ y₂).length),
      (mkList x y₀ y₁ y₂)[j]'hj =
        if j = p0 then x
        else if j = p1 then y₀
        else if j = p2 then y₁
        else if j = p3 then y₂
        else 0 := by
    intro c _ x y₀ y₁ y₂ j hj
    have hform : mkList x y₀ y₁ y₂ =
        List.replicate l₁ (0 : Fin c) ++ x ::
        (List.replicate (l₀ + b 0) (0 : Fin c) ++ y₀ ::
        (List.replicate (b 1) (0 : Fin c) ++ y₁ ::
        (List.replicate (b 2) (0 : Fin c) ++ y₂ :: List.replicate (b 3) (0 : Fin c)))) := by
      rw [hmk_eq]; simp [List.append_assoc]
    rw [list_getElem_eq_of_eq hform hj, getElem_replicate_append_cons]
    by_cases h0l : j < l₁
    · rw [dif_pos h0l]; simp only [p0, p1, p2, p3]; split_ifs <;> omega
    · rw [dif_neg h0l]
      by_cases h0e : j = l₁
      · rw [dif_pos h0e]; simp only [p0]; rw [if_pos h0e]
      · rw [dif_neg h0e, getElem_replicate_append_cons]
        by_cases h1l : j - l₁ - 1 < l₀ + b 0
        · rw [dif_pos h1l]; simp only [p0, p1, p2, p3]; split_ifs <;> omega
        · rw [dif_neg h1l]
          by_cases h1e : j - l₁ - 1 = l₀ + b 0
          · rw [dif_pos h1e]; simp only [p0, p1]; rw [if_neg (by omega), if_pos (by omega)]
          · rw [dif_neg h1e, getElem_replicate_append_cons]
            by_cases h2l : j - l₁ - 1 - (l₀ + b 0) - 1 < b 1
            · rw [dif_pos h2l]; simp only [p0, p1, p2, p3]; split_ifs <;> omega
            · rw [dif_neg h2l]
              by_cases h2e : j - l₁ - 1 - (l₀ + b 0) - 1 = b 1
              · rw [dif_pos h2e]; simp only [p0, p1, p2]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              · rw [dif_neg h2e, getElem_replicate_append_cons]
                by_cases h3l : j - l₁ - 1 - (l₀ + b 0) - 1 - b 1 - 1 < b 2
                · rw [dif_pos h3l]; simp only [p0, p1, p2, p3]; split_ifs <;> omega
                · rw [dif_neg h3l]
                  by_cases h3e : j - l₁ - 1 - (l₀ + b 0) - 1 - b 1 - 1 = b 2
                  · rw [dif_pos h3e]; simp only [p0, p1, p2, p3]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                  · rw [dif_neg h3e, List.getElem_replicate]; simp only [p0, p1, p2, p3]; split_ifs <;> omega
  have hmom_congr : ∀ {c : ℕ} {m₁ m₂ : ℕ} (hm : m₁ = m₂) (Q : Fin c → Fin c → ℝ)
      (C₁ : Fin m₁ → Fin c) (C₂ : Fin m₂ → Fin c),
      (∀ i : Fin m₁, C₁ i = C₂ (i.cast hm)) →
      synchronizedMixedMoment Q C₁ = synchronizedMixedMoment Q C₂ := by
    intro c m₁ m₂ hm Q C₁ C₂ hC
    subst hm
    have hfun : C₁ = C₂ := funext fun i => by simpa using hC i
    rw [hfun]
  let lNat := mkList (c := 2) 1 1 1 1
  have hlNat : lNat.length = L := hlen 1 1 1 1
  let posFn : Fin 4 → Fin lNat.length
    | ⟨0, _⟩ => ⟨p0, by rw [hlNat]; dsimp [p0, L]; omega⟩
    | ⟨1, _⟩ => ⟨p1, by rw [hlNat]; dsimp [p1, L]; omega⟩
    | ⟨2, _⟩ => ⟨p2, by rw [hlNat]; dsimp [p2, L]; omega⟩
    | ⟨3, _⟩ => ⟨p3, by rw [hlNat]; dsimp [p3, L]; omega⟩
  have hpos_mono : StrictMono posFn := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> exact Fin.mk_lt_mk.mpr (by dsimp only [posFn, p0, p1, p2, p3]; omega)
  let pos : Fin 4 ↪o Fin lNat.length := OrderEmbedding.ofStrictMono posFn hpos_mono
  have hpos_iff : ∀ j : Fin lNat.length, lNat.get j = 1 ↔ j ∈ Set.range pos := by
    intro j
    rw [List.get_eq_getElem, hget]
    constructor
    · intro h1
      by_cases h0 : j.val = p0
      · exact ⟨⟨0, by decide⟩, Fin.ext h0.symm⟩
      · by_cases h1' : j.val = p1
        · exact ⟨⟨1, by decide⟩, Fin.ext h1'.symm⟩
        · by_cases h2 : j.val = p2
          · exact ⟨⟨2, by decide⟩, Fin.ext h2.symm⟩
          · by_cases h3 : j.val = p3
            · exact ⟨⟨3, by decide⟩, Fin.ext h3.symm⟩
            · simp [h0, h1', h2, h3] at h1
    · rintro ⟨i, hi⟩
      have hv : (posFn i).val = j.val := congrArg Fin.val hi
      rw [← hv]
      fin_cases i
      · dsimp only [posFn]; rw [if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p1]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p2]; omega), if_neg (by dsimp only [p1, p2]; omega), if_pos rfl]
      · dsimp only [posFn]; rw [if_neg (by dsimp only [p0, p3]; omega), if_neg (by dsimp only [p1, p3]; omega),
          if_neg (by dsimp only [p2, p3]; omega), if_pos rfl]
  rw [synchronizedMixedMoment_fourB_split q lNat.get pos hpos_iff]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  refine hmom_congr (hlNat.trans (hlen _ _ _ _).symm) _ _ _ fun j => ?_
  rw [List.get_eq_getElem, hget]; simp only [Fin.val_cast]
  by_cases h0 : j.val = p0
  · rw [if_pos h0]
    have hj : j = pos ⟨0, by decide⟩ := Fin.ext h0
    rw [hj, splitFourBWord_at_pos]; simp
  · by_cases h1' : j.val = p1
    · rw [if_neg h0, if_pos h1']
      have hj : j = pos ⟨1, by decide⟩ := Fin.ext h1'
      rw [hj, splitFourBWord_at_pos]
      fin_cases c₂ <;> simp
    · by_cases h2 : j.val = p2
      · rw [if_neg h0, if_neg h1', if_pos h2]
        have hj : j = pos ⟨2, by decide⟩ := Fin.ext h2
        rw [hj, splitFourBWord_at_pos]
        fin_cases c₂ <;> simp
      · by_cases h3 : j.val = p3
        · rw [if_neg h0, if_neg h1', if_neg h2, if_pos h3]
          have hj : j = pos ⟨3, by decide⟩ := Fin.ext h3
          rw [hj, splitFourBWord_at_pos]
          fin_cases c₂ <;> simp
        · rw [if_neg h0, if_neg h1', if_neg h2, if_neg h3]
          unfold splitFourBWord
          rw [dif_neg]
          rintro ⟨i, hi⟩
          have hv : (posFn i).val = j.val := congrArg Fin.val hi
          fin_cases i <;> (dsimp only [posFn] at hv; omega)

/-- Finite polynomial cubic profile in the monic `q`-Hermite tensor basis `H_{d 0} ⊗ H_{d 1} ⊗ H_{d 2} ⊗ H_{d 3}`. -/
abbrev CubicProfile := (Fin 4 → ℕ) →₀ ℝ

/-- Basis cubic word with arbitrary matter colors `(col₀, col₁, col₂)`. -/
def cubicBasisWord {c : ℕ} [NeZero c] (col₀ col₁ col₂ : Fin c) (q : ℝ) (d : Fin 4 → ℕ) :
    SynchronizedAlgebra c :=
  qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ col₀ * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ col₁ *
    qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ col₂ * qHermiteAlg q (d 3)

/-- Native 2-color cubic word associated to `ψ : CubicProfile`. -/
def cubicWordNat (q : ℝ) (ψ : CubicProfile) : SynchronizedAlgebra 2 :=
  ψ.sum fun d α => α • cubicBasisWord (c := 2) 1 1 1 q d

/-- Split 4-color cubic word with through-color `1` at `cPos` and internal-pair color `bMid` at the other two slots. -/
def cubicWordSplit (q : ℝ) (bMid : Fin 4) (cPos : Fin 3) (ψ : CubicProfile) : SynchronizedAlgebra 4 :=
  ψ.sum fun d α => α • cubicBasisWord (c := 4)
    (if cPos = 0 then 1 else bMid) (if cPos = 1 then 1 else bMid) (if cPos = 2 then 1 else bMid) q d

/-- Three-distinct-color cubic word `W_σ(ψ)` with matter colors `1 + σ 0, 1 + σ 1, 1 + σ 2`. -/
def cubicWordThree (q : ℝ) (σ : Equiv.Perm (Fin 3)) (ψ : CubicProfile) : SynchronizedAlgebra 4 :=
  ψ.sum fun d α => α • cubicBasisWord (c := 4)
    ⟨1 + (σ 0).val, by omega⟩ ⟨1 + (σ 1).val, by omega⟩ ⟨1 + (σ 2).val, by omega⟩ q d

/-- Exact one-`B` projection component `Φ^{(cPos)}` on a basis tuple `d : Fin 4 → ℕ`. -/
def proj1BBasis (q : ℝ) (cPos : Fin 3) (d : Fin 4 → ℕ) : SynchronizedAlgebra 2 :=
  match cPos with
  | ⟨0, _⟩ =>
      (q ^ 2) ^ (d 2) • (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
        (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3)))
  | ⟨1, _⟩ =>
      qHermiteAlg q (d 0) *
        contractWick1BList (c := 2) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
        qHermiteAlg q (d 3)
  | ⟨2, _⟩ =>
      (q ^ 2) ^ (d 1) • ((qHermiteAlg q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
        FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3))

/-- Exact one-`B` projection component `Φ^{(cPos)}(ψ)` in `SynchronizedAlgebra 2`. -/
def proj1BComp (q : ℝ) (cPos : Fin 3) (ψ : CubicProfile) : SynchronizedAlgebra 2 :=
  ψ.sum fun d α => α • proj1BBasis q cPos d

/-- Full orthogonal one-`B` projection `P_{1B}(W(ψ)) = ∑_{c < 3} Φ^{(c)}(ψ)` in `SynchronizedAlgebra 2`. -/
def proj1B (q : ℝ) (ψ : CubicProfile) : SynchronizedAlgebra 2 :=
  ∑ cPos : Fin 3, proj1BComp q cPos ψ

/-- Helper: expand `cubicBasisWord` as a finite 4-fold sum of `monoCubicList` words. -/
private theorem cubicBasisWord_expand {c : ℕ} [NeZero c] (col₀ col₁ col₂ : Fin c) (q : ℝ) (d : Fin 4 → ℕ) :
    cubicBasisWord col₀ col₁ col₂ q d =
      ∑ k₀ ∈ Finset.range ((qHermitePoly q (d 0)).natDegree + 1),
      ∑ k₁ ∈ Finset.range ((qHermitePoly q (d 1)).natDegree + 1),
      ∑ k₂ ∈ Finset.range ((qHermitePoly q (d 2)).natDegree + 1),
      ∑ k₃ ∈ Finset.range ((qHermitePoly q (d 3)).natDegree + 1),
        ((qHermitePoly q (d 0)).coeff k₀ * (qHermitePoly q (d 1)).coeff k₁ *
          (qHermitePoly q (d 2)).coeff k₂ * (qHermitePoly q (d 3)).coeff k₃) •
        synchronizedPolynomialWord (monoCubicList col₀ col₁ col₂ ![k₀, k₁, k₂, k₃]) := by
  have hH : ∀ i : Fin 4, qHermiteAlg (c := c) q (d i) =
      ∑ k ∈ Finset.range ((qHermitePoly q (d i)).natDegree + 1),
        (qHermitePoly q (d i)).coeff k • genA ^ k := fun i => by
    rw [← evalPolyA_qHermitePoly, evalPolyA, Polynomial.aeval_eq_sum_range]
  unfold cubicBasisWord
  rw [hH 0]
  simp only [Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k₀ _ => ?_
  rw [hH 1]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [hH 2]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [hH 3]
  simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul,
    synchronizedPolynomialWord_monoCubicList, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val]
  refine Finset.sum_congr rfl fun k₃ _ => ?_
  congr 1; ring

/-- Exact 15-pairing splitting identity lifted to all `CubicProfile` elements. -/
theorem synchronizedTrace_cubicNat_split (q : ℝ) (ψ₁ ψ₂ : CubicProfile) :
    synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ₁) * cubicWordNat q ψ₂) =
      (∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        synchronizedTrace (splitColorQ q) (star (cubicWordSplit q 2 c₁ ψ₁) * cubicWordSplit q 3 c₂ ψ₂)) +
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        kendallKernel (q ^ 4) σ τ *
          synchronizedTrace (threeColorQ q) (star (cubicWordThree q σ ψ₁) * cubicWordThree q τ ψ₂) := by
  -- First prove for basis tuples `d₁, d₂ : Fin 4 → ℕ`, then sum over `ψ₁.support × ψ₂.support`
  have hbasis : ∀ d₁ d₂ : Fin 4 → ℕ,
      synchronizedTrace (nativeQ q) (star (cubicBasisWord 1 1 1 q d₁) * cubicBasisWord 1 1 1 q d₂) =
        (∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          synchronizedTrace (splitColorQ q)
            (star (cubicBasisWord (c := 4)
                (if c₁ = 0 then 1 else 2) (if c₁ = 1 then 1 else 2) (if c₁ = 2 then 1 else 2) q d₁) *
              cubicBasisWord (c := 4)
                (if c₂ = 0 then 1 else 3) (if c₂ = 1 then 1 else 3) (if c₂ = 2 then 1 else 3) q d₂)) +
        (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
          kendallKernel (q ^ 4) σ τ *
            synchronizedTrace (threeColorQ q)
              (star (cubicBasisWord (c := 4)
                  ⟨1 + (σ 0).val, by omega⟩ ⟨1 + (σ 1).val, by omega⟩ ⟨1 + (σ 2).val, by omega⟩ q d₁) *
                cubicBasisWord (c := 4)
                  ⟨1 + (τ 0).val, by omega⟩ ⟨1 + (τ 1).val, by omega⟩ ⟨1 + (τ 2).val, by omega⟩ q d₂) := by
    intro d₁ d₂
    have hexp_pair : ∀ {c : ℕ} [NeZero c] (Q : Fin c → Fin c → ℝ)
        (x₀ x₁ x₂ y₀ y₁ y₂ : Fin c),
        synchronizedTrace Q (star (cubicBasisWord x₀ x₁ x₂ q d₁) * cubicBasisWord y₀ y₁ y₂ q d₂) =
        ∑ k₀ ∈ Finset.range ((qHermitePoly q (d₁ 0)).natDegree + 1),
        ∑ k₁ ∈ Finset.range ((qHermitePoly q (d₁ 1)).natDegree + 1),
        ∑ k₂ ∈ Finset.range ((qHermitePoly q (d₁ 2)).natDegree + 1),
        ∑ k₃ ∈ Finset.range ((qHermitePoly q (d₁ 3)).natDegree + 1),
        ∑ l₀ ∈ Finset.range ((qHermitePoly q (d₂ 0)).natDegree + 1),
        ∑ l₁ ∈ Finset.range ((qHermitePoly q (d₂ 1)).natDegree + 1),
        ∑ l₂ ∈ Finset.range ((qHermitePoly q (d₂ 2)).natDegree + 1),
        ∑ l₃ ∈ Finset.range ((qHermitePoly q (d₂ 3)).natDegree + 1),
          ((qHermitePoly q (d₁ 0)).coeff k₀ * (qHermitePoly q (d₁ 1)).coeff k₁ *
            (qHermitePoly q (d₁ 2)).coeff k₂ * (qHermitePoly q (d₁ 3)).coeff k₃) *
          (((qHermitePoly q (d₂ 0)).coeff l₀ * (qHermitePoly q (d₂ 1)).coeff l₁ *
            (qHermitePoly q (d₂ 2)).coeff l₂ * (qHermitePoly q (d₂ 3)).coeff l₃) *
          synchronizedTrace Q
            (star (synchronizedPolynomialWord (monoCubicList x₀ x₁ x₂ ![k₀, k₁, k₂, k₃])) *
              synchronizedPolynomialWord (monoCubicList y₀ y₁ y₂ ![l₀, l₁, l₂, l₃]))) := by
      intro c _ Q x₀ x₁ x₂ y₀ y₁ y₂
      rw [cubicBasisWord_expand x₀ x₁ x₂ q d₁]
      simp only [star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun k₀ _ => ?_
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      refine Finset.sum_congr rfl fun k₃ _ => ?_
      rw [star_smul_sync, smul_mul_assoc, map_smul, smul_eq_mul]
      rw [cubicBasisWord_expand y₀ y₁ y₂ q d₂]
      simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum]
    simp_rw [hexp_pair]
    -- Pull the 8-fold sum over `(k₀..k₃, l₀..l₃)` to the outside on the RHS
    have hcomm8 : ∀ {ι : Type} [Fintype ι] (F : ι → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ i : ι, ∑ k₀ ∈ Finset.range ((qHermitePoly q (d₁ 0)).natDegree + 1),
          ∑ k₁ ∈ Finset.range ((qHermitePoly q (d₁ 1)).natDegree + 1),
          ∑ k₂ ∈ Finset.range ((qHermitePoly q (d₁ 2)).natDegree + 1),
          ∑ k₃ ∈ Finset.range ((qHermitePoly q (d₁ 3)).natDegree + 1),
          ∑ l₀ ∈ Finset.range ((qHermitePoly q (d₂ 0)).natDegree + 1),
          ∑ l₁ ∈ Finset.range ((qHermitePoly q (d₂ 1)).natDegree + 1),
          ∑ l₂ ∈ Finset.range ((qHermitePoly q (d₂ 2)).natDegree + 1),
          ∑ l₃ ∈ Finset.range ((qHermitePoly q (d₂ 3)).natDegree + 1), F i k₀ k₁ k₂ k₃ l₀ l₁ l₂ l₃) =
        ∑ k₀ ∈ Finset.range ((qHermitePoly q (d₁ 0)).natDegree + 1),
        ∑ k₁ ∈ Finset.range ((qHermitePoly q (d₁ 1)).natDegree + 1),
        ∑ k₂ ∈ Finset.range ((qHermitePoly q (d₁ 2)).natDegree + 1),
        ∑ k₃ ∈ Finset.range ((qHermitePoly q (d₁ 3)).natDegree + 1),
        ∑ l₀ ∈ Finset.range ((qHermitePoly q (d₂ 0)).natDegree + 1),
        ∑ l₁ ∈ Finset.range ((qHermitePoly q (d₂ 1)).natDegree + 1),
        ∑ l₂ ∈ Finset.range ((qHermitePoly q (d₂ 2)).natDegree + 1),
        ∑ l₃ ∈ Finset.range ((qHermitePoly q (d₂ 3)).natDegree + 1), ∑ i : ι, F i k₀ k₁ k₂ k₃ l₀ l₁ l₂ l₃ := by
      intro ι _ F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; rw [Finset.mul_sum]; arg 2; ext σ; rw [Finset.mul_sum]; arg 2; ext τ
      simp only [Finset.mul_sum]
    conv_rhs =>
      arg 1; arg 2; ext c₁; rw [hcomm8 (ι := Fin 3)]
    conv_rhs =>
      arg 2; arg 2; ext σ; rw [hcomm8 (ι := Equiv.Perm (Fin 3))]
    rw [hcomm8 (ι := Fin 3), hcomm8 (ι := Equiv.Perm (Fin 3))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₀ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₃ _ => ?_
    rw [synchronizedTrace_monoCubic_split q ![k₀, k₁, k₂, k₃] ![l₀, l₁, l₂, l₃]]
    simp only [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  unfold cubicWordNat cubicWordSplit cubicWordThree Finsupp.sum
  have hlin : ∀ {c : ℕ} (Q : Fin c → Fin c → ℝ)
      (f₁ f₂ : (Fin 4 → ℕ) → SynchronizedAlgebra c),
      synchronizedTrace Q
        (star (∑ d₁ ∈ ψ₁.support, ψ₁ d₁ • f₁ d₁) * ∑ d₂ ∈ ψ₂.support, ψ₂ d₂ • f₂ d₂) =
      ∑ d₁ ∈ ψ₁.support, ∑ d₂ ∈ ψ₂.support,
        ψ₁ d₁ * (ψ₂ d₂ * synchronizedTrace Q (star (f₁ d₁) * f₂ d₂)) := by
    intro c Q f₁ f₂
    rw [star_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [star_smul_sync, smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  simp_rw [hlin]
  have hcomm2 : ∀ {ι : Type} [Fintype ι] (F : ι → (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ),
      (∑ i : ι, ∑ d₁ ∈ ψ₁.support, ∑ d₂ ∈ ψ₂.support, F i d₁ d₂) =
        ∑ d₁ ∈ ψ₁.support, ∑ d₂ ∈ ψ₂.support, ∑ i : ι, F i d₁ d₂ := by
    intro ι _ F
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  conv_rhs =>
    arg 2; rw [Finset.mul_sum]; arg 2; ext σ; rw [Finset.mul_sum]; arg 2; ext τ
    simp only [Finset.mul_sum]
  conv_rhs =>
    arg 1; arg 2; ext c₁; rw [hcomm2 (ι := Fin 3)]
  conv_rhs =>
    arg 2; arg 2; ext σ; rw [hcomm2 (ι := Equiv.Perm (Fin 3))]
  rw [hcomm2 (ι := Fin 3), hcomm2 (ι := Equiv.Perm (Fin 3))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [hbasis d₁ d₂]
  simp only [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

/-- Exact in-place contraction of a right-split cubic word `cubicWordSplit q 3 cPos ψ` into `embedNat (proj1BComp q cPos ψ)`. -/
theorem synchronizedTrace_splitR_eq_proj1B {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (cPos : Fin 3) (ψ : CubicProfile) {p : SynchronizedAlgebra 4} (hp : colorFree 3 p) :
    synchronizedTrace (splitColorQ q) (p * cubicWordSplit q 3 cPos ψ) =
      synchronizedTrace (splitColorQ q) (p * embedNat (proj1BComp q cPos ψ)) := by
  have hQ := splitColorQ_mem_Icc hq0 hq1
  have hs := splitColorQ_symm q
  unfold cubicWordSplit proj1BComp Finsupp.sum
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  fin_cases cPos
  · -- `cPos = 0`: `B_R` wraps `H_{d 2}`
    change synchronizedTrace (splitColorQ q)
        (p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 3 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (p * embedNat ((q ^ 2) ^ d 2 •
        (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3)))))
    have hL : p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 3 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 3)) =
        (p * qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1)) *
          (FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 3) * qHermiteAlg q (d 3) := by
      simp only [mul_assoc]
    have hfreeL : colorFree (3 : Fin 4) (p * qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1)) :=
      colorFree_mul (colorFree_mul (colorFree_mul hp (colorFree_qHermiteAlg (by decide) q _))
        (colorFree_ι (by decide))) (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (3 : Fin 4) (qHermiteAlg q (d 3)) := colorFree_qHermiteAlg (by decide) q _
    rw [hL, synchronizedTrace_contract_innerB (splitColorQ q) q hQ hs 3 (by decide) rfl rfl (d 2) hfreeL hfreeR]
    simp only [map_smul, map_mul, embedNat_qHermiteAlg, embedNat_ι, mul_smul_comm, smul_eq_mul, mul_assoc]
    rfl
  · -- `cPos = 1`: `B_R` wraps `H_{d 1} * B_T * H_{d 2}`
    change synchronizedTrace (splitColorQ q)
        (p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 1 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (p * embedNat (qHermiteAlg q (d 0) *
        contractWick1BList (c := 2) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
        qHermiteAlg q (d 3)))
    have hmid : qHermiteAlg (c := 4) q (d 1) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 2) =
        evalWick1BList (c := 4) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) := by
      rw [evalWick1BList_expandPolyRight, evalPolyA_qHermitePoly]
    have hL : p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 1 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 3)) =
        (p * qHermiteAlg q (d 0)) *
          (FreeAlgebra.ι ℝ 3 * evalWick1BList q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
            FreeAlgebra.ι ℝ 3) * qHermiteAlg q (d 3) := by
      rw [← hmid]; simp only [mul_assoc]
    have hfreeL : colorFree (3 : Fin 4) (p * qHermiteAlg q (d 0)) :=
      colorFree_mul hp (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (3 : Fin 4) (qHermiteAlg q (d 3)) := colorFree_qHermiteAlg (by decide) q _
    rw [hL, synchronizedTrace_contract_crossingB_list (splitColorQ q) q hQ hs 1 3
      (by decide) (by decide) (by decide) rfl rfl rfl rfl _ hfreeL hfreeR]
    simp only [map_mul, embedNat_qHermiteAlg, embedNat_contractWick1BList, mul_assoc]
  · -- `cPos = 2`: `B_R` wraps `H_{d 1}`
    change synchronizedTrace (splitColorQ q)
        (p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 3 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (p * embedNat ((q ^ 2) ^ d 1 •
        ((qHermiteAlg q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
          FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3))))
    have hL : p * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 3 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) =
        (p * qHermiteAlg q (d 0)) *
          (FreeAlgebra.ι ℝ 3 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 3) *
          (qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) := by
      simp only [mul_assoc]
    have hfreeL : colorFree (3 : Fin 4) (p * qHermiteAlg q (d 0)) :=
      colorFree_mul hp (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (3 : Fin 4) (qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) :=
      colorFree_mul (colorFree_mul (colorFree_qHermiteAlg (by decide) q _) (colorFree_ι (by decide)))
        (colorFree_qHermiteAlg (by decide) q _)
    rw [hL, synchronizedTrace_contract_innerB (splitColorQ q) q hQ hs 3 (by decide) rfl rfl (d 1) hfreeL hfreeR]
    simp only [map_smul, map_mul, embedNat_qHermiteAlg, embedNat_ι, mul_smul_comm, smul_eq_mul, mul_assoc]
    rfl

/-- Exact contraction of a left-split cubic word `star (cubicWordSplit q 2 cPos ψ)` into
`star (embedNat (proj1BComp q cPos ψ))`. -/
theorem synchronizedTrace_splitL_eq_proj1B {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (cPos : Fin 3) (ψ : CubicProfile) {r : SynchronizedAlgebra 4} (hr : colorFree 2 r) :
    synchronizedTrace (splitColorQ q) (star (cubicWordSplit q 2 cPos ψ) * r) =
      synchronizedTrace (splitColorQ q) (star (embedNat (proj1BComp q cPos ψ)) * r) := by
  have hQ := splitColorQ_mem_Icc hq0 hq1
  have hs := splitColorQ_symm q
  -- Take `star` inside `synchronizedTrace`, contract on the right with color `2` instead of `3`!
  rw [← synchronized_trace_star (splitColorQ q) hQ hs (star (cubicWordSplit q 2 cPos ψ) * r),
    ← synchronized_trace_star (splitColorQ q) hQ hs (star (embedNat (proj1BComp q cPos ψ)) * r)]
  simp only [StarMul.star_mul, star_star]
  have hfree : colorFree 2 (star r) := colorFree_star hr
  unfold cubicWordSplit proj1BComp Finsupp.sum
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  fin_cases cPos
  · change synchronizedTrace (splitColorQ q)
        (star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 2 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (star r * embedNat ((q ^ 2) ^ d 2 •
        (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
          (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3)))))
    have hL : star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 2 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 3)) =
        (star r * qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1)) *
          (FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 2) * qHermiteAlg q (d 3) := by
      simp only [mul_assoc]
    have hfreeL : colorFree (2 : Fin 4) (star r * qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 1)) :=
      colorFree_mul (colorFree_mul (colorFree_mul hfree (colorFree_qHermiteAlg (by decide) q _))
        (colorFree_ι (by decide))) (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (2 : Fin 4) (qHermiteAlg q (d 3)) := colorFree_qHermiteAlg (by decide) q _
    rw [hL, synchronizedTrace_contract_innerB (splitColorQ q) q hQ hs 2 (by decide) rfl rfl (d 2) hfreeL hfreeR]
    simp only [map_smul, map_mul, embedNat_qHermiteAlg, embedNat_ι, mul_smul_comm, smul_eq_mul, mul_assoc]
    rfl
  · change synchronizedTrace (splitColorQ q)
        (star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 1 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (star r * embedNat (qHermiteAlg q (d 0) *
        contractWick1BList (c := 2) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
        qHermiteAlg q (d 3)))
    have hmid : qHermiteAlg (c := 4) q (d 1) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 2) =
        evalWick1BList (c := 4) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) := by
      rw [evalWick1BList_expandPolyRight, evalPolyA_qHermitePoly]
    have hL : star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 1 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 3)) =
        (star r * qHermiteAlg q (d 0)) *
          (FreeAlgebra.ι ℝ 2 * evalWick1BList q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
            FreeAlgebra.ι ℝ 2) * qHermiteAlg q (d 3) := by
      rw [← hmid]; simp only [mul_assoc]
    have hfreeL : colorFree (2 : Fin 4) (star r * qHermiteAlg q (d 0)) :=
      colorFree_mul hfree (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (2 : Fin 4) (qHermiteAlg q (d 3)) := colorFree_qHermiteAlg (by decide) q _
    rw [hL, synchronizedTrace_contract_crossingB_list (splitColorQ q) q hQ hs 1 2
      (by decide) (by decide) (by decide) rfl rfl rfl rfl _ hfreeL hfreeR]
    simp only [map_mul, embedNat_qHermiteAlg, embedNat_contractWick1BList, mul_assoc]
  · change synchronizedTrace (splitColorQ q)
        (star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 2 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3))) =
      synchronizedTrace (splitColorQ q) (star r * embedNat ((q ^ 2) ^ d 1 •
        ((qHermiteAlg q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
          FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3))))
    have hL : star r * (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 2 *
          qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) =
        (star r * qHermiteAlg q (d 0)) *
          (FreeAlgebra.ι ℝ 2 * qHermiteAlg q (d 1) * FreeAlgebra.ι ℝ 2) *
          (qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) := by
      simp only [mul_assoc]
    have hfreeL : colorFree (2 : Fin 4) (star r * qHermiteAlg q (d 0)) :=
      colorFree_mul hfree (colorFree_qHermiteAlg (by decide) q _)
    have hfreeR : colorFree (2 : Fin 4) (qHermiteAlg q (d 2) * FreeAlgebra.ι ℝ 1 * qHermiteAlg q (d 3)) :=
      colorFree_mul (colorFree_mul (colorFree_qHermiteAlg (by decide) q _) (colorFree_ι (by decide)))
        (colorFree_qHermiteAlg (by decide) q _)
    rw [hL, synchronizedTrace_contract_innerB (splitColorQ q) q hQ hs 2 (by decide) rfl rfl (d 1) hfreeL hfreeR]
    simp only [map_smul, map_mul, embedNat_qHermiteAlg, embedNat_ι, mul_smul_comm, smul_eq_mul, mul_assoc]
    rfl

/-- Exact 9-pairing identification: for every `(c₁, c₂) ∈ Fin 3 × Fin 3`,
`τ_{split}(W_{1, c₁}^{L*} W_{2, c₂}^R) = τ_{nat}(Φ^{(c₁)}(ψ₁)^* Φ^{(c₂)}(ψ₂))`. -/
theorem synchronizedTrace_split_pair_eq_proj1B {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c₁ c₂ : Fin 3) (ψ₁ ψ₂ : CubicProfile) :
    synchronizedTrace (splitColorQ q) (star (cubicWordSplit q 2 c₁ ψ₁) * cubicWordSplit q 3 c₂ ψ₂) =
      synchronizedTrace (nativeQ q) (star (proj1BComp q c₁ ψ₁) * proj1BComp q c₂ ψ₂) := by
  have hfree3 : colorFree (3 : Fin 4) (star (cubicWordSplit q 2 c₁ ψ₁)) := by
    refine colorFree_star ?_
    unfold cubicWordSplit Finsupp.sum
    refine Finset.sum_induction (p := colorFree 3) _ (fun _ _ => colorFree_add) (colorFree_zero 3) ?_
    intro d _
    refine colorFree_smul _ ?_
    unfold cubicBasisWord
    refine colorFree_mul (colorFree_mul (colorFree_mul (colorFree_mul (colorFree_mul (colorFree_mul
      (colorFree_qHermiteAlg (by decide) q _)
      (colorFree_ι (by split_ifs <;> decide)))
      (colorFree_qHermiteAlg (by decide) q _))
      (colorFree_ι (by split_ifs <;> decide)))
      (colorFree_qHermiteAlg (by decide) q _))
      (colorFree_ι (by split_ifs <;> decide)))
      (colorFree_qHermiteAlg (by decide) q _)
  rw [synchronizedTrace_splitR_eq_proj1B hq0 hq1 c₂ ψ₂ hfree3,
    synchronizedTrace_splitL_eq_proj1B hq0 hq1 c₁ ψ₁ (colorFree_embedNat (by decide) (by decide) _),
    ← embedNat_star, ← map_mul, synchronizedTrace_splitColorQ_embedNat]

/-- Exact orthogonality of `cubicWordNat q ψ - proj1B q ψ` to EVERY one-`B` monomial `A^{l₀} B A^{l₁}`
(and hence to the entire one-`B` bimodule `M_{1B}`). -/
theorem proj1B_orthog_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (l₀ l₁ : ℕ) (ψ : CubicProfile) :
    synchronizedTrace (nativeQ q)
      (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 2) * genA ^ l₁) *
        (cubicWordNat q ψ - proj1B q ψ)) = 0 := by
  rw [mul_sub, map_sub, sub_eq_zero]
  -- Expand LHS via `synchronizedTrace_monoOneB_cubic_split`, then contract each `c₂` via `synchronizedTrace_splitR_eq_proj1B`
  have hsplit : synchronizedTrace (nativeQ q)
      (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 2) * genA ^ l₁) * cubicWordNat q ψ) =
      ∑ c₂ : Fin 3, synchronizedTrace (splitColorQ q)
        (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 4) * genA ^ l₁) * cubicWordSplit q 3 c₂ ψ) := by
    unfold cubicWordNat cubicWordSplit Finsupp.sum
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [cubicBasisWord_expand, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    have hcomm4 : ∀ (F : Fin 3 → ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ c₂ : Fin 3,
          ∑ k₀ ∈ Finset.range ((qHermitePoly q (d 0)).natDegree + 1),
          ∑ k₁ ∈ Finset.range ((qHermitePoly q (d 1)).natDegree + 1),
          ∑ k₂ ∈ Finset.range ((qHermitePoly q (d 2)).natDegree + 1),
          ∑ k₃ ∈ Finset.range ((qHermitePoly q (d 3)).natDegree + 1), F c₂ k₀ k₁ k₂ k₃) =
        ∑ k₀ ∈ Finset.range ((qHermitePoly q (d 0)).natDegree + 1),
        ∑ k₁ ∈ Finset.range ((qHermitePoly q (d 1)).natDegree + 1),
        ∑ k₂ ∈ Finset.range ((qHermitePoly q (d 2)).natDegree + 1),
        ∑ k₃ ∈ Finset.range ((qHermitePoly q (d 3)).natDegree + 1),
          ∑ c₂ : Fin 3, F c₂ k₀ k₁ k₂ k₃ := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm4]
    refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₃ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact synchronizedTrace_monoOneB_cubic_split q l₀ l₁ ![k₀, k₁, k₂, k₃]
  rw [hsplit]
  clear hsplit
  unfold proj1B
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  have hfree : colorFree (3 : Fin 4) (star (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 4) * genA ^ l₁)) := by
    refine colorFree_star (colorFree_mul (colorFree_mul ?_ (colorFree_ι (by decide))) ?_)
    · induction l₀ with
      | zero => rw [pow_zero]; exact colorFree_one 3
      | succ k ihk => rw [pow_succ]; exact colorFree_mul ihk (colorFree_ι (by decide : (0 : Fin 4) ≠ 3))
    · induction l₁ with
      | zero => rw [pow_zero]; exact colorFree_one 3
      | succ k ihk => rw [pow_succ]; exact colorFree_mul ihk (colorFree_ι (by decide : (0 : Fin 4) ≠ 3))
  rw [synchronizedTrace_splitR_eq_proj1B hq0 hq1 c₂ ψ hfree]
  have hemb : genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 4) * genA ^ l₁ =
      embedNat (genA ^ l₀ * FreeAlgebra.ι ℝ (1 : Fin 2) * genA ^ l₁) := by
    simp only [map_mul, map_pow, genA, embedNat_ι]; rfl
  rw [hemb, ← embedNat_star, ← map_mul, synchronizedTrace_splitColorQ_embedNat]

/-- Subspace predicate: `h` lies in the linear span of `A^{l₀} B A^{l₁}` in `SynchronizedAlgebra 2`. -/
def inOneBSubspace (h : SynchronizedAlgebra 2) : Prop :=
  ∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ ψ : CubicProfile,
    synchronizedTrace (nativeQ q) (star h * (cubicWordNat q ψ - proj1B q ψ)) = 0

theorem inOneBSubspace_zero : inOneBSubspace 0 := fun _ _ _ _ => by simp

theorem inOneBSubspace_add {h₁ h₂ : SynchronizedAlgebra 2} (H₁ : inOneBSubspace h₁)
    (H₂ : inOneBSubspace h₂) : inOneBSubspace (h₁ + h₂) := fun q hq0 hq1 ψ => by
  rw [star_add, add_mul, map_add, H₁ q hq0 hq1 ψ, H₂ q hq0 hq1 ψ, add_zero]

theorem inOneBSubspace_smul (α : ℝ) {h : SynchronizedAlgebra 2} (H : inOneBSubspace h) :
    inOneBSubspace (α • h) := fun q hq0 hq1 ψ => by
  rw [star_smul_sync, smul_mul_assoc, map_smul, H q hq0 hq1 ψ, smul_zero]

theorem inOneBSubspace_sub {h₁ h₂ : SynchronizedAlgebra 2} (H₁ : inOneBSubspace h₁)
    (H₂ : inOneBSubspace h₂) : inOneBSubspace (h₁ - h₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h₂]
  exact inOneBSubspace_add H₁ (inOneBSubspace_smul (-1) H₂)

theorem inOneBSubspace_poly_mul (P R : Polynomial ℝ) :
    inOneBSubspace (evalPolyA P * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA R) := fun q hq0 hq1 ψ => by
  have hP : evalPolyA (c := 2) P = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • genA ^ k := by
    rw [evalPolyA, Polynomial.aeval_eq_sum_range]
  have hR : evalPolyA (c := 2) R = ∑ l ∈ Finset.range (R.natDegree + 1), R.coeff l • genA ^ l := by
    rw [evalPolyA, Polynomial.aeval_eq_sum_range]
  rw [hP, hR]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, star_sum,
    star_smul_sync, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rw [proj1B_orthog_mono hq0 hq1 l k ψ, mul_zero, mul_zero]

/-- Representation of every `wick1BAlg q 1 m n` as a finite linear combination of
`evalPolyA P * B * evalPolyA R`. -/
private theorem wick1BAlg_poly_rep (q : ℝ) (m n : ℕ) :
    ∃ s : List (Polynomial ℝ × Polynomial ℝ),
      wick1BAlg (c := 2) q 1 m n =
        (s.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum := by
  have hm1 : ∀ l : List (Polynomial ℝ × Polynomial ℝ),
      ((l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (pr.2 * Polynomial.X)).sum) =
      (l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum * genA := by
    intro l; induction l with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [iht]
      congr 1
      simp only [evalPolyA, map_mul, Polynomial.aeval_X, mul_assoc]
  have hm2 : ∀ (α : ℝ) (l : List (Polynomial ℝ × Polynomial ℝ)),
      ((l.map fun pr => evalPolyA (Polynomial.C α * pr.1) * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum) =
      α • (l.map fun pr => evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2).sum := by
    intro α l; induction l with
    | nil => simp
    | cons hd tl iht =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [iht]
      congr 1
      simp only [evalPolyA, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, smul_mul_assoc]
  induction n using Nat.strong_induction_on generalizing m with
  | h n ihn =>
    match m, n with
    | m, 0 =>
      refine ⟨[(qHermitePoly q m, 1)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evalPolyA_qHermitePoly]
      simp only [evalPolyA, map_one, mul_one, wick1BAlg]
    | 0, 1 =>
      refine ⟨[(1, Polynomial.X)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [evalPolyA, map_one, one_mul, Polynomial.aeval_X, wick1BAlg, qHermiteAlg]
    | m + 1, 1 =>
      refine ⟨[(qHermitePoly q (m + 1), Polynomial.X),
        (Polynomial.C (-(q ^ 2 * qInt q (m + 1))) * qHermitePoly q m, 1)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        wick1BAlg, ← evalPolyA_qHermitePoly]
      simp only [evalPolyA, map_mul, map_one, mul_one,
        Polynomial.aeval_X, Polynomial.aeval_C, ← Algebra.smul_def, neg_smul, neg_mul,
        smul_mul_assoc, sub_eq_add_neg, mul_assoc]
    | 0, n + 2 =>
      obtain ⟨s₁, hs₁⟩ := ihn (n + 1) (by omega) 0
      obtain ⟨s₀, hs₀⟩ := ihn n (by omega) 0
      refine ⟨s₁.map (fun pr => (pr.1, pr.2 * Polynomial.X)) ++
          s₀.map (fun pr => (Polynomial.C (-qInt q (n + 1)) * pr.1, pr.2)), ?_⟩
      rw [wick1BAlg, hs₁, hs₀]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hm1, hm2,
        neg_smul, sub_eq_add_neg]
    | m + 1, n + 2 =>
      obtain ⟨s₁, hs₁⟩ := ihn (n + 1) (by omega) (m + 1)
      obtain ⟨s₀, hs₀⟩ := ihn n (by omega) (m + 1)
      obtain ⟨s₂, hs₂⟩ := ihn (n + 1) (by omega) m
      refine ⟨s₁.map (fun pr => (pr.1, pr.2 * Polynomial.X)) ++
          s₀.map (fun pr => (Polynomial.C (-qInt q (n + 1)) * pr.1, pr.2)) ++
          s₂.map (fun pr => (Polynomial.C (-(q ^ (n + 1) * q ^ 2 * qInt q (m + 1))) * pr.1, pr.2)), ?_⟩
      rw [wick1BAlg, hs₁, hs₀, hs₂]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hm1, hm2,
        neg_smul, sub_eq_add_neg]

/-- Every `wick1BAlg q 1 m n` lies in the linear span of `A^{l₀} B A^{l₁}` (hence satisfies `inOneBSubspace`). -/
theorem wick1BAlg_inOneBSubspace (q : ℝ) (m n : ℕ) :
    inOneBSubspace (wick1BAlg (c := 2) q 1 m n) := by
  obtain ⟨s, hs⟩ := wick1BAlg_poly_rep q m n
  rw [hs]
  clear hs
  induction s with
  | nil => exact inOneBSubspace_zero
  | cons hd tl iht =>
    simp only [List.map_cons, List.sum_cons]
    exact inOneBSubspace_add (inOneBSubspace_poly_mul hd.1 hd.2) iht

/-- Every `proj1B q ψ` lies in the one-`B` subspace, hence is orthogonal to `cubicWordNat q ψ - proj1B q ψ`! -/
theorem proj1B_inOneBSubspace (q : ℝ) (ψ : CubicProfile) : inOneBSubspace (proj1B q ψ) := by
  have hwrap : ∀ (P R : Polynomial ℝ) (L : List (ℝ × ℕ × ℕ)),
      inOneBSubspace (evalPolyA P * contractWick1BList (c := 2) q 1 L * evalPolyA R) := by
    intro P R L
    induction L with
    | nil => simp [contractWick1BList, inOneBSubspace_zero]
    | cons hd tl iht =>
      rcases hd with ⟨α, m, n⟩
      simp only [contractWick1BList, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      refine inOneBSubspace_add (inOneBSubspace_smul _ ?_) iht
      obtain ⟨s, hs⟩ := wick1BAlg_poly_rep q m n
      rw [hs]
      clear hs
      induction s with
      | nil => simp [inOneBSubspace_zero]
      | cons pr stl ihs =>
        simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
        refine inOneBSubspace_add ?_ ihs
        have heq : evalPolyA P * (evalPolyA pr.1 * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA pr.2) * evalPolyA R =
            evalPolyA (P * pr.1) * FreeAlgebra.ι ℝ (1 : Fin 2) * evalPolyA (pr.2 * R) := by
          simp only [evalPolyA, map_mul, mul_assoc]
        rw [heq]; exact inOneBSubspace_poly_mul _ _
  unfold proj1B
  refine Finset.sum_induction (p := inOneBSubspace) _ (fun _ _ => inOneBSubspace_add) inOneBSubspace_zero ?_
  intro cPos _
  unfold proj1BComp Finsupp.sum
  refine Finset.sum_induction (p := inOneBSubspace) _ (fun _ _ => inOneBSubspace_add) inOneBSubspace_zero ?_
  intro d _
  refine inOneBSubspace_smul _ ?_
  fin_cases cPos
  · change inOneBSubspace ((q ^ 2) ^ (d 2) • (qHermiteAlg q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
      (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3))))
    refine inOneBSubspace_smul _ ?_
    have heq : qHermiteAlg (c := 2) q (d 0) * FreeAlgebra.ι ℝ (1 : Fin 2) *
        (qHermiteAlg q (d 1) * qHermiteAlg q (d 2) * qHermiteAlg q (d 3)) =
        evalPolyA (qHermitePoly q (d 0)) * FreeAlgebra.ι ℝ 1 *
          evalPolyA (qHermitePoly q (d 1) * qHermitePoly q (d 2) * qHermitePoly q (d 3)) := by
      rw [← evalPolyA_qHermitePoly, ← evalPolyA_qHermitePoly, ← evalPolyA_qHermitePoly,
        ← evalPolyA_qHermitePoly]
      simp only [evalPolyA, map_mul]
    rw [heq]; exact inOneBSubspace_poly_mul _ _
  · change inOneBSubspace (qHermiteAlg q (d 0) *
      contractWick1BList (c := 2) q 1 (wick1BExpandPolyRight q (d 1) (qHermitePoly q (d 2))) *
      qHermiteAlg q (d 3))
    rw [← evalPolyA_qHermitePoly q (d 0), ← evalPolyA_qHermitePoly q (d 3)]
    exact hwrap _ _ _
  · change inOneBSubspace ((q ^ 2) ^ (d 1) • ((qHermiteAlg q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
      FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3)))
    refine inOneBSubspace_smul _ ?_
    have heq : (qHermiteAlg (c := 2) q (d 0) * qHermiteAlg q (d 1) * qHermiteAlg q (d 2)) *
        FreeAlgebra.ι ℝ (1 : Fin 2) * qHermiteAlg q (d 3) =
        evalPolyA (qHermitePoly q (d 0) * qHermitePoly q (d 1) * qHermitePoly q (d 2)) *
          FreeAlgebra.ι ℝ 1 * evalPolyA (qHermitePoly q (d 3)) := by
      rw [← evalPolyA_qHermitePoly, ← evalPolyA_qHermitePoly, ← evalPolyA_qHermitePoly,
        ← evalPolyA_qHermitePoly]
      simp only [evalPolyA, map_mul]
    rw [heq]; exact inOneBSubspace_poly_mul _ _

/-- **Exact 9-term cancellation identity:** for every `q ∈ [0, 1]` and every `ψ : CubicProfile`,
`‖(I - P_{1B}) W(ψ)‖₂² = (1 / 6) ∑_{σ, τ ∈ S_3} K_{στ}(q^4) ⟨W_σ(ψ), W_τ(ψ)⟩_{3col}`. -/
theorem cubic_projected_norm_eq_threeColor {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ψ : CubicProfile) :
    synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) =
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        kendallKernel (q ^ 4) σ τ *
          synchronizedTrace (threeColorQ q) (star (cubicWordThree q σ ψ) * cubicWordThree q τ ψ) := by
  have hQ := nativeQ_mem_Icc hq0 hq1
  have hs := nativeQ_symm q
  have horth1 : synchronizedTrace (nativeQ q) (star (proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) = 0 :=
    proj1B_inOneBSubspace q ψ q hq0 hq1 ψ
  have horth2 : synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ - proj1B q ψ) * proj1B q ψ) = 0 := by
    rw [← synchronized_trace_star (nativeQ q) hQ hs, StarMul.star_mul, star_star]
    exact horth1
  have hpyth : synchronizedTrace (nativeQ q)
      (star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ)) =
      synchronizedTrace (nativeQ q) (star (cubicWordNat q ψ) * cubicWordNat q ψ) -
      synchronizedTrace (nativeQ q) (star (proj1B q ψ) * proj1B q ψ) := by
    have hexp : star (cubicWordNat q ψ - proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ) =
        star (cubicWordNat q ψ) * cubicWordNat q ψ - star (proj1B q ψ) * proj1B q ψ -
          star (proj1B q ψ) * (cubicWordNat q ψ - proj1B q ψ) -
          star (cubicWordNat q ψ - proj1B q ψ) * proj1B q ψ := by
      simp only [star_sub, sub_mul, mul_sub]; abel
    rw [hexp, map_sub, map_sub, map_sub, horth1, horth2, sub_zero, sub_zero]
  rw [hpyth, synchronizedTrace_cubicNat_split q ψ ψ]
  have h9 : synchronizedTrace (nativeQ q) (star (proj1B q ψ) * proj1B q ψ) =
      ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
        synchronizedTrace (splitColorQ q) (star (cubicWordSplit q 2 c₁ ψ) * cubicWordSplit q 3 c₂ ψ) := by
    unfold proj1B
    rw [star_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c₂ _ =>
      (synchronizedTrace_split_pair_eq_proj1B hq0 hq1 c₁ c₂ ψ ψ).symm
  rw [h9]
  ring

/-- Polynomial evaluation of `ψ : CubicProfile` at `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def evalCubicProfile (q : ℝ) (ψ : CubicProfile) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  ψ.sum fun d α => α * (qHermitePoly q (d 0)).eval x₀ * (qHermitePoly q (d 1)).eval x₁ *
    (qHermitePoly q (d 2)).eval x₂ * (qHermitePoly q (d 3)).eval x₃

/-- **Exact `η₃` diagonal identity:** for EVERY `σ ∈ S_3` and EVERY `ψ : CubicProfile`,
`G_{σ, σ}(ψ) = τ_{3col}(W_σ(ψ)^* W_σ(ψ)) = ∫ ψ(x₀, x₁, x₂, x₃)² K(x₀,x₁) K(x₁,x₂) K(x₂,x₃) dμ⁴`. -/
theorem threeColor_diag_eq_eta3_norm {lam : ℝ} (hl : 0 < lam) (σ : Equiv.Perm (Fin 3))
    (ψ : CubicProfile) :
    synchronizedTrace (threeColorQ (canonicalHeatQ lam))
      (star (cubicWordThree (canonicalHeatQ lam) σ ψ) * cubicWordThree (canonicalHeatQ lam) σ ψ) =
    ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
      (evalCubicProfile (canonicalHeatQ lam) ψ x₀ x₁ x₂ x₃) ^ 2 *
        mehlerKernel lam (canonicalHeatQ lam ^ 2) x₀ x₁ *
        mehlerKernel lam (canonicalHeatQ lam ^ 2) x₁ x₂ *
        mehlerKernel lam (canonicalHeatQ lam ^ 2) x₂ x₃
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hr0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hr1 : q ^ 2 < 1 := by nlinarith
  have hQ := threeColorQ_mem_Icc hq0.le hq1.le
  have hs := threeColorQ_symm q
  let c0 : Fin 4 := ⟨1 + (σ 0).val, by omega⟩
  let c1 : Fin 4 := ⟨1 + (σ 1).val, by omega⟩
  let c2 : Fin 4 := ⟨1 + (σ 2).val, by omega⟩
  have hc0_ne0 : c0 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only [c0] at this; omega
  have hc1_ne0 : c1 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only [c1] at this; omega
  have hc2_ne0 : c2 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only [c2] at this; omega
  have hc01 : c0 ≠ c1 := fun h => by
    have := congrArg Fin.val h; simp only [c0, c1, add_right_inj] at this
    exact absurd (σ.injective (Fin.ext this)) (by decide)
  have hc02 : c0 ≠ c2 := fun h => by
    have := congrArg Fin.val h; simp only [c0, c2, add_right_inj] at this
    exact absurd (σ.injective (Fin.ext this)) (by decide)
  have hc12 : c1 ≠ c2 := fun h => by
    have := congrArg Fin.val h; simp only [c1, c2, add_right_inj] at this
    exact absurd (σ.injective (Fin.ext this)) (by decide)
  -- Helper: evaluate `threeColorQ` trace on a pair of basis tuples `(d₁, d₂)` via 3 inner `B`-contractions!
  have hbasis : ∀ d₁ d₂ : Fin 4 → ℕ,
      synchronizedTrace (threeColorQ q)
        (star (cubicBasisWord (c := 4) c0 c1 c2 q d₁) * cubicBasisWord (c := 4) c0 c1 c2 q d₂) =
      ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        ((qHermitePoly q (d₁ 0)).eval x₀ * (qHermitePoly q (d₁ 1)).eval x₁ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₁ 3)).eval x₃) *
        ((qHermitePoly q (d₂ 0)).eval x₀ * (qHermitePoly q (d₂ 1)).eval x₁ *
          (qHermitePoly q (d₂ 2)).eval x₂ * (qHermitePoly q (d₂ 3)).eval x₃) *
        mehlerKernel lam (q ^ 2) x₀ x₁ * mehlerKernel lam (q ^ 2) x₁ x₂ * mehlerKernel lam (q ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    intro d₁ d₂
    let P0 := qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)
    let P1 := qHermitePoly q (d₁ 1) * polyMehler q P0 * qHermitePoly q (d₂ 1)
    let P2 := qHermitePoly q (d₁ 2) * polyMehler q P1 * qHermitePoly q (d₂ 2)
    let P3 := qHermitePoly q (d₁ 3) * polyMehler q P2 * qHermitePoly q (d₂ 3)
    have hq_0c : ∀ x : Fin 4, x ≠ 0 → threeColorQ q 0 x = q ^ 2 := by
      intro x hx
      rcases x with ⟨_ | k, hk⟩
      · exact (hx rfl).elim
      · rfl
    -- Step 1: contract `c0`
    have hstep0 : synchronizedTrace (threeColorQ q)
        (star (cubicBasisWord (c := 4) c0 c1 c2 q d₁) * cubicBasisWord (c := 4) c0 c1 c2 q d₂) =
        synchronizedTrace (threeColorQ q)
          ((qHermiteAlg q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2) * FreeAlgebra.ι ℝ c1 *
            qHermiteAlg q (d₁ 1)) * (FreeAlgebra.ι ℝ c0 * evalPolyA P0 * FreeAlgebra.ι ℝ c0) *
            (qHermiteAlg q (d₂ 1) * FreeAlgebra.ι ℝ c1 * qHermiteAlg q (d₂ 2) * FreeAlgebra.ι ℝ c2 *
              qHermiteAlg q (d₂ 3))) := by
      congr 1
      unfold cubicBasisWord P0
      simp only [StarMul.star_mul, star_qHermiteAlg, FreeAlgebra.star_ι]
      simp only [← evalPolyA_qHermitePoly, evalPolyA, map_mul, mul_assoc]
    have hfree0L : colorFree c0 (qHermiteAlg q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2) *
        FreeAlgebra.ι ℝ c1 * qHermiteAlg q (d₁ 1)) :=
      colorFree_mul (colorFree_mul (colorFree_mul (colorFree_mul
        (colorFree_qHermiteAlg hc0_ne0 q _) (colorFree_ι hc02.symm))
        (colorFree_qHermiteAlg hc0_ne0 q _)) (colorFree_ι hc01.symm))
        (colorFree_qHermiteAlg hc0_ne0 q _)
    have hfree0R : colorFree c0 (qHermiteAlg q (d₂ 1) * FreeAlgebra.ι ℝ c1 * qHermiteAlg q (d₂ 2) *
        FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₂ 3)) :=
      colorFree_mul (colorFree_mul (colorFree_mul (colorFree_mul
        (colorFree_qHermiteAlg hc0_ne0 q _) (colorFree_ι hc01.symm))
        (colorFree_qHermiteAlg hc0_ne0 q _)) (colorFree_ι hc02.symm))
        (colorFree_qHermiteAlg hc0_ne0 q _)
    rw [hstep0, synchronizedTrace_contract_innerB_poly (threeColorQ q) q hQ hs c0 hc0_ne0 rfl
      (hq_0c c0 hc0_ne0) P0 hfree0L hfree0R]
    -- Step 2: contract `c1`
    have hstep1 : (qHermiteAlg (c := 4) q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2) *
          FreeAlgebra.ι ℝ c1 * qHermiteAlg q (d₁ 1)) * evalPolyA (polyMehler q P0) *
          (qHermiteAlg q (d₂ 1) * FreeAlgebra.ι ℝ c1 * qHermiteAlg q (d₂ 2) * FreeAlgebra.ι ℝ c2 *
            qHermiteAlg q (d₂ 3)) =
        (qHermiteAlg q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2)) *
          (FreeAlgebra.ι ℝ c1 * evalPolyA P1 * FreeAlgebra.ι ℝ c1) *
          (qHermiteAlg q (d₂ 2) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₂ 3)) := by
      unfold P1; simp only [← evalPolyA_qHermitePoly, evalPolyA, map_mul, mul_assoc]
    have hfree1L : colorFree c1 (qHermiteAlg q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2)) :=
      colorFree_mul (colorFree_mul (colorFree_qHermiteAlg hc1_ne0 q _) (colorFree_ι hc12.symm))
        (colorFree_qHermiteAlg hc1_ne0 q _)
    have hfree1R : colorFree c1 (qHermiteAlg q (d₂ 2) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₂ 3)) :=
      colorFree_mul (colorFree_mul (colorFree_qHermiteAlg hc1_ne0 q _) (colorFree_ι hc12.symm))
        (colorFree_qHermiteAlg hc1_ne0 q _)
    rw [hstep1, synchronizedTrace_contract_innerB_poly (threeColorQ q) q hQ hs c1 hc1_ne0 rfl
      (hq_0c c1 hc1_ne0) P1 hfree1L hfree1R]
    -- Step 3: contract `c2`
    have hstep2 : (qHermiteAlg (c := 4) q (d₁ 3) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₁ 2)) *
          evalPolyA (polyMehler q P1) *
          (qHermiteAlg q (d₂ 2) * FreeAlgebra.ι ℝ c2 * qHermiteAlg q (d₂ 3)) =
        qHermiteAlg q (d₁ 3) * (FreeAlgebra.ι ℝ c2 * evalPolyA P2 * FreeAlgebra.ι ℝ c2) *
          qHermiteAlg q (d₂ 3) := by
      unfold P2; simp only [← evalPolyA_qHermitePoly, evalPolyA, map_mul, mul_assoc]
    rw [hstep2, synchronizedTrace_contract_innerB_poly (threeColorQ q) q hQ hs c2 hc2_ne0 rfl
      (hq_0c c2 hc2_ne0) P2 (colorFree_qHermiteAlg hc2_ne0 q _) (colorFree_qHermiteAlg hc2_ne0 q _)]
    -- Step 4: convert pure-`A` trace to `∫ P3 dμ` and unfold `polyMehler` three times!
    have hstep3 : qHermiteAlg (c := 4) q (d₁ 3) * evalPolyA (polyMehler q P2) * qHermiteAlg q (d₂ 3) =
        evalPolyA P3 := by
      unfold P3; simp only [← evalPolyA_qHermitePoly, evalPolyA, map_mul, mul_assoc]
    rw [hstep3, synchronizedTrace_evalPolyA_eq_integral hl (threeColorQ q) rfl P3]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
    simp only [P3, Polynomial.eval_mul]
    rw [polyMehler_eval_eq_integral hl P2 hx₃, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₂ hx₂
    simp only [P2, Polynomial.eval_mul]
    rw [polyMehler_eval_eq_integral hl P1 hx₂]
    have hfac2 : (qHermitePoly q (d₁ 3)).eval x₃ *
        ((qHermitePoly q (d₁ 2)).eval x₂ *
          (∫ x₁, P1.eval x₁ * mehlerKernel lam (q ^ 2) x₂ x₁ ∂(qLaw hl : Measure ℝ)) *
          (qHermitePoly q (d₂ 2)).eval x₂ * mehlerKernel lam (q ^ 2) x₃ x₂) *
        (qHermitePoly q (d₂ 3)).eval x₃ =
        ∫ x₁, ((qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
          mehlerKernel lam (q ^ 2) x₂ x₃) * (P1.eval x₁ * mehlerKernel lam (q ^ 2) x₁ x₂)
        ∂(qLaw hl : Measure ℝ) := by
      rw [integral_const_mul]
      have hsym2 : mehlerKernel lam (q ^ 2) x₃ x₂ = mehlerKernel lam (q ^ 2) x₂ x₃ :=
        mehlerKernel_symm lam (q ^ 2) x₃ x₂
      have hsym1 : (fun x₁ => P1.eval x₁ * mehlerKernel lam (q ^ 2) x₂ x₁) =
          fun x₁ => P1.eval x₁ * mehlerKernel lam (q ^ 2) x₁ x₂ := by
        funext x₁; rw [mehlerKernel_symm]
      rw [hsym2, hsym1]; ring
    rw [hfac2]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x₁ hx₁
    simp only [P1, Polynomial.eval_mul]
    rw [polyMehler_eval_eq_integral hl P0 hx₁]
    have hsym0 : (fun x₀ => P0.eval x₀ * mehlerKernel lam (q ^ 2) x₁ x₀) =
        fun x₀ => P0.eval x₀ * mehlerKernel lam (q ^ 2) x₀ x₁ := by
      funext x₀; rw [mehlerKernel_symm]
    rw [hsym0]
    have hfac1 : ((qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ *
        (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
        mehlerKernel lam (q ^ 2) x₂ x₃) *
        ((qHermitePoly q (d₁ 1)).eval x₁ *
          (∫ x₀, P0.eval x₀ * mehlerKernel lam (q ^ 2) x₀ x₁ ∂(qLaw hl : Measure ℝ)) *
          (qHermitePoly q (d₂ 1)).eval x₁ * mehlerKernel lam (q ^ 2) x₁ x₂) =
        ∫ x₀, ((qHermitePoly q (d₁ 0)).eval x₀ * (qHermitePoly q (d₁ 1)).eval x₁ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₁ 3)).eval x₃) *
          ((qHermitePoly q (d₂ 0)).eval x₀ * (qHermitePoly q (d₂ 1)).eval x₁ *
            (qHermitePoly q (d₂ 2)).eval x₂ * (qHermitePoly q (d₂ 3)).eval x₃) *
          mehlerKernel lam (q ^ 2) x₀ x₁ * mehlerKernel lam (q ^ 2) x₁ x₂ * mehlerKernel lam (q ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) := by
      rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
      simp only [P0, Polynomial.eval_mul]; ring
    exact hfac1
  -- Expand LHS over `d₁, d₂ ∈ ψ.support` and match the 4-fold integral of `(evalCubicProfile q ψ)²`!
  unfold cubicWordThree Finsupp.sum
  rw [star_sum, Finset.sum_mul, map_sum]
  have hlhs_exp : (∑ d₁ ∈ ψ.support, synchronizedTrace (threeColorQ q)
      (star (ψ d₁ • cubicBasisWord c0 c1 c2 q d₁) *
        ∑ d₂ ∈ ψ.support, ψ d₂ • cubicBasisWord c0 c1 c2 q d₂)) =
      ∑ d₁ ∈ ψ.support, ∑ d₂ ∈ ψ.support, ψ d₁ * (ψ d₂ *
        ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
          ((qHermitePoly q (d₁ 0)).eval x₀ * (qHermitePoly q (d₁ 1)).eval x₁ *
            (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₁ 3)).eval x₃) *
          ((qHermitePoly q (d₂ 0)).eval x₀ * (qHermitePoly q (d₂ 1)).eval x₁ *
            (qHermitePoly q (d₂ 2)).eval x₂ * (qHermitePoly q (d₂ 3)).eval x₃) *
          mehlerKernel lam (q ^ 2) x₀ x₁ * mehlerKernel lam (q ^ 2) x₁ x₂ * mehlerKernel lam (q ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [star_smul_sync, smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, hbasis d₁ d₂]
  change (∑ d₁ ∈ ψ.support, synchronizedTrace (threeColorQ q)
      (star (ψ d₁ • cubicBasisWord c0 c1 c2 q d₁) *
        ∑ d₂ ∈ ψ.support, ψ d₂ • cubicBasisWord c0 c1 c2 q d₂)) = _
  rw [hlhs_exp]
  -- Pull the finite double sum inside the 4 nested integrals using continuity on compact `Icc`
  let K01 (x₀ x₁ : ℝ) := mehlerKernel lam (q ^ 2) x₀ x₁
  let B (d : Fin 4 → ℕ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
    (qHermitePoly q (d 0)).eval x₀ * (qHermitePoly q (d 1)).eval x₁ *
    (qHermitePoly q (d 2)).eval x₂ * (qHermitePoly q (d 3)).eval x₃
  let F (d₁ d₂ : Fin 4 → ℕ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
    ψ d₁ * (ψ d₂ * (B d₁ x₀ x₁ x₂ x₃ * B d₂ x₀ x₁ x₂ x₃ * K01 x₀ x₁ * K01 x₁ x₂ * K01 x₂ x₃))
  have hint0 : ∀ d₁ d₂ x₁ x₂ x₃, x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      Integrable (fun x₀ => F d₁ d₂ x₀ x₁ x₂ x₃) (qLaw hl : Measure ℝ) := fun d₁ d₂ x₁ x₂ x₃ hx₁ => by
    refine qLaw_integrable_of_continuousOn hl ?_
    have hK : ContinuousOn (fun x₀ => K01 x₀ x₁) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      have h := mehlerKernel_continuousOn_right hl hr0 hr1 hx₁
      exact h.congr fun x₀ _ => mehlerKernel_symm lam (q ^ 2) x₀ x₁
    have hP : Continuous (fun x₀ => (qHermitePoly q (d₁ 0)).eval x₀ * (qHermitePoly q (d₂ 0)).eval x₀) :=
      (qHermitePoly q (d₁ 0)).continuous.mul (qHermitePoly q (d₂ 0)).continuous
    have hfun : (fun x₀ => F d₁ d₂ x₀ x₁ x₂ x₃) = fun x₀ =>
        (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 1)).eval x₁ * (qHermitePoly q (d₁ 2)).eval x₂ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 1)).eval x₁ *
          (qHermitePoly q (d₂ 2)).eval x₂ * (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₁ x₂ * K01 x₂ x₃)) *
        (((qHermitePoly q (d₁ 0)).eval x₀ * (qHermitePoly q (d₂ 0)).eval x₀) * K01 x₀ x₁) := by
      funext x₀; dsimp only [F, B]; ring
    rw [hfun]
    exact continuousOn_const.mul (hP.continuousOn.mul hK)
  -- Express each `∫ x₀, F d₁ d₂` in closed polynomial form (using `polyMehler_eval_eq_integral`) so continuity in `x₁, x₂, x₃` is automatic!
  have hpoly0 : ∀ d₁ d₂ x₁ x₂ x₃, x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      (∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ)) =
        ψ d₁ * ψ d₂ * ((polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0))).eval x₁ *
          (qHermitePoly q (d₁ 1)).eval x₁ * (qHermitePoly q (d₂ 1)).eval x₁ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₁ x₂ * K01 x₂ x₃) := by
    intro d₁ d₂ x₁ x₂ x₃ hx₁
    have hfun : (fun x₀ => F d₁ d₂ x₀ x₁ x₂ x₃) = fun x₀ =>
        (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 1)).eval x₁ * (qHermitePoly q (d₂ 1)).eval x₁ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₁ x₂ * K01 x₂ x₃)) *
        ((qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)).eval x₀ * mehlerKernel lam (q ^ 2) x₁ x₀) := by
      funext x₀; dsimp only [F, B, K01]; rw [Polynomial.eval_mul, mehlerKernel_symm lam (q ^ 2) x₁ x₀]; ring
    rw [hfun, integral_const_mul, ← polyMehler_eval_eq_integral hl _ hx₁]; ring
  have hpoly1 : ∀ d₁ d₂ x₂ x₃, x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      Integrable (fun x₁ => ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) ∧
      (∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
        ψ d₁ * ψ d₂ * ((polyMehler q (qHermitePoly q (d₁ 1) *
            polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)) * qHermitePoly q (d₂ 1))).eval x₂ *
          (qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₂ x₃) := by
    intro d₁ d₂ x₂ x₃ hx₂
    let Q1 := qHermitePoly q (d₁ 1) * polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)) * qHermitePoly q (d₂ 1)
    have hae : (fun x₁ => ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ)) =ᵐ[(qLaw hl : Measure ℝ)]
        fun x₁ => (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 2)).eval x₂ * (qHermitePoly q (d₂ 2)).eval x₂ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₂ x₃)) *
          (Q1.eval x₁ * mehlerKernel lam (q ^ 2) x₂ x₁) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x₁ hx₁
      rw [hpoly0 d₁ d₂ x₁ x₂ x₃ hx₁]
      dsimp only [Q1, K01]; simp only [Polynomial.eval_mul]; rw [mehlerKernel_symm lam (q ^ 2) x₂ x₁]; ring
    have hintR : Integrable (fun x₁ => (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 2)).eval x₂ *
        (qHermitePoly q (d₂ 2)).eval x₂ * (qHermitePoly q (d₁ 3)).eval x₃ *
        (qHermitePoly q (d₂ 3)).eval x₃ * K01 x₂ x₃)) * (Q1.eval x₁ * mehlerKernel lam (q ^ 2) x₂ x₁))
        (qLaw hl : Measure ℝ) :=
      qLaw_integrable_of_continuousOn hl (continuousOn_const.mul (Q1.continuous.continuousOn.mul
        (mehlerKernel_continuousOn_right hl hr0 hr1 hx₂)))
    refine ⟨hintR.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul, ← polyMehler_eval_eq_integral hl Q1 hx₂]; ring
  have hpoly2 : ∀ d₁ d₂ x₃, x₃ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      Integrable (fun x₂ => ∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))
        (qLaw hl : Measure ℝ) ∧
      (∫ x₂, ∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
        ψ d₁ * ψ d₂ * ((polyMehler q (qHermitePoly q (d₁ 2) *
            polyMehler q (qHermitePoly q (d₁ 1) *
              polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)) * qHermitePoly q (d₂ 1)) *
            qHermitePoly q (d₂ 2))).eval x₃ *
          (qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃) := by
    intro d₁ d₂ x₃ hx₃
    let Q2 := qHermitePoly q (d₁ 2) *
      polyMehler q (qHermitePoly q (d₁ 1) * polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)) *
        qHermitePoly q (d₂ 1)) * qHermitePoly q (d₂ 2)
    have hae : (fun x₂ => ∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃ ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))
        =ᵐ[(qLaw hl : Measure ℝ)]
        fun x₂ => (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 3)).eval x₃ * (qHermitePoly q (d₂ 3)).eval x₃)) *
          (Q2.eval x₂ * mehlerKernel lam (q ^ 2) x₃ x₂) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x₂ hx₂
      rw [(hpoly1 d₁ d₂ x₂ x₃ hx₂).2]
      dsimp only [Q2, K01]; simp only [Polynomial.eval_mul]; rw [mehlerKernel_symm lam (q ^ 2) x₃ x₂]; ring
    have hintR : Integrable (fun x₂ => (ψ d₁ * ψ d₂ * ((qHermitePoly q (d₁ 3)).eval x₃ *
        (qHermitePoly q (d₂ 3)).eval x₃)) * (Q2.eval x₂ * mehlerKernel lam (q ^ 2) x₃ x₂))
        (qLaw hl : Measure ℝ) :=
      qLaw_integrable_of_continuousOn hl (continuousOn_const.mul (Q2.continuous.continuousOn.mul
        (mehlerKernel_continuousOn_right hl hr0 hr1 hx₃)))
    refine ⟨hintR.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul, ← polyMehler_eval_eq_integral hl Q2 hx₃]; ring
  have hint3 : ∀ d₁ d₂, Integrable (fun x₃ => ∫ x₂, ∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
    intro d₁ d₂
    let Q3 := Polynomial.C (ψ d₁ * ψ d₂) * (polyMehler q (qHermitePoly q (d₁ 2) *
      polyMehler q (qHermitePoly q (d₁ 1) * polyMehler q (qHermitePoly q (d₁ 0) * qHermitePoly q (d₂ 0)) *
        qHermitePoly q (d₂ 1)) * qHermitePoly q (d₂ 2)) * qHermitePoly q (d₁ 3) * qHermitePoly q (d₂ 3))
    have hae : (fun x₃ => ∫ x₂, ∫ x₁, ∫ x₀, F d₁ d₂ x₀ x₁ x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =ᵐ[(qLaw hl : Measure ℝ)]
        fun x₃ => Q3.eval x₃ := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
      rw [(hpoly2 d₁ d₂ x₃ hx₃).2]
      simp only [Q3, Polynomial.eval_mul, Polynomial.eval_C]
    exact (qLaw_integrable_of_continuousOn hl Q3.continuous.continuousOn).congr hae.symm
  -- Now move `∑ d₁ ∈ ψ.support, ∑ d₂ ∈ ψ.support` inside all 4 integrals cleanly!
  have hgoal_lhs : (∑ d₁ ∈ ψ.support, ∑ d₂ ∈ ψ.support, ψ d₁ * (ψ d₂ *
      ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀, B d₁ x₀ x₁ x₂ x₃ * B d₂ x₀ x₁ x₂ x₃ *
        K01 x₀ x₁ * K01 x₁ x₂ * K01 x₂ x₃
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))) =
      ∑ p ∈ ψ.support ×ˢ ψ.support, ∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀, F p.1 p.2 x₀ x₁ x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    simp_rw [← integral_const_mul]; rfl
  rw [hgoal_lhs, ← integral_finset_sum _ (fun p _ => hint3 p.1 p.2)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
  rw [← integral_finset_sum _ (fun p _ => (hpoly2 p.1 p.2 x₃ hx₃).1)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₂ hx₂
  rw [← integral_finset_sum _ (fun p _ => (hpoly1 p.1 p.2 x₂ x₃ hx₂).1)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₁ hx₁
  rw [← integral_finset_sum _ (fun p _ => hint0 p.1 p.2 x₁ x₂ x₃ hx₁)]
  refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
  dsimp only
  rw [Finset.sum_product]
  unfold evalCubicProfile Finsupp.sum
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  dsimp only [F]; dsimp only [B, K01]; dsimp only [q]; ring

/-- **Three-distinct-color uniform `L²(η₃)` coercivity of the projected native cubic Gram:**
for EVERY `lam > 0` and EVERY `ψ : CubicProfile`,
`(1 - q^4)^3 · ∫ ψ(x₀,x₁,x₂,x₃)² K_{01} K_{12} K_{23} dμ⁴ ≤ ‖(I - P_{1B}) W(ψ)‖₂²`. -/
theorem cubic_projected_coercive_eta3 {lam : ℝ} (hl : 0 < lam) (ψ : CubicProfile) :
    (1 - canonicalHeatQ lam ^ 4) ^ 3 *
      (∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile (canonicalHeatQ lam) ψ x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₀ x₁ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₁ x₂ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) ≤
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (cubicWordNat (canonicalHeatQ lam) ψ - proj1B (canonicalHeatQ lam) ψ) *
        (cubicWordNat (canonicalHeatQ lam) ψ - proj1B (canonicalHeatQ lam) ψ)) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  have hρ0 : 0 ≤ q ^ 4 := by positivity
  have hρ1 : q ^ 4 ≤ 1 := by
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg q]
  rw [cubic_projected_norm_eq_threeColor hq0 hq1 ψ]
  have hschur := kendallKernel_schur_coercive hq0 hq1 hρ0 hρ1 (fun σ => cubicWordThree q σ ψ)
  have hdiag : (∑ σ : Equiv.Perm (Fin 3),
      synchronizedTrace (threeColorQ q) (star (cubicWordThree q σ ψ) * cubicWordThree q σ ψ)) =
      6 * (∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile q ψ x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (q ^ 2) x₀ x₁ *
          mehlerKernel lam (q ^ 2) x₁ x₂ *
          mehlerKernel lam (q ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) := by
    dsimp only [q]
    simp_rw [threeColor_diag_eq_eta3_norm hl _ ψ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [Nat.factorial]
  rw [hdiag] at hschur
  linarith

/-- **Complexified (Hermitian cyclic) `L²(η₃)` coercivity:** since `synchronizedTrace (nativeQ q)` is
real-valued and symmetric (`⟨W₁, W₂⟩ = ⟨W₂, W₁⟩`), the complex projected Gram norm-squared of
`ψ_re + i ψ_im` splits additively as `‖(I - P_{1B}) W(ψ_re)‖₂² + ‖(I - P_{1B}) W(ψ_im)‖₂²`,
giving the identical `(1 - q^4)^3` lower bound on BOTH Hermitian components. -/
theorem cubic_projected_coercive_complex {lam : ℝ} (hl : 0 < lam) (ψ_re ψ_im : CubicProfile) :
    (1 - canonicalHeatQ lam ^ 4) ^ 3 *
      ((∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile (canonicalHeatQ lam) ψ_re x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₀ x₁ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₁ x₂ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
       (∫ x₃, ∫ x₂, ∫ x₁, ∫ x₀,
        (evalCubicProfile (canonicalHeatQ lam) ψ_im x₀ x₁ x₂ x₃) ^ 2 *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₀ x₁ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₁ x₂ *
          mehlerKernel lam (canonicalHeatQ lam ^ 2) x₂ x₃
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))) ≤
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (cubicWordNat (canonicalHeatQ lam) ψ_re - proj1B (canonicalHeatQ lam) ψ_re) *
        (cubicWordNat (canonicalHeatQ lam) ψ_re - proj1B (canonicalHeatQ lam) ψ_re)) +
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
      (star (cubicWordNat (canonicalHeatQ lam) ψ_im - proj1B (canonicalHeatQ lam) ψ_im) *
        (cubicWordNat (canonicalHeatQ lam) ψ_im - proj1B (canonicalHeatQ lam) ψ_im)) := by
  rw [mul_add]
  exact add_le_add (cubic_projected_coercive_eta3 hl ψ_re) (cubic_projected_coercive_eta3 hl ψ_im)

end SixBirdsBH.Replica.Gravitational.WallChart
