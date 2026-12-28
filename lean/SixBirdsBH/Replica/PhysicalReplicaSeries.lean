import SixBirdsBH.Replica.PhysicalReplicaSlotted
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Ordered exponential expansions and summable bounds for the physical
replica-word errors. -/
noncomputable section
open Finset NormedSpace MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace SixBirdsBH.Replica

def expTerm (x : ℝ) (n : ℕ) : ℝ := x^n / n.factorial

private theorem exp_term_sum (x : ℝ) : HasSum (expTerm x) (Real.exp x) := by
  simpa only [expTerm, Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp x

private theorem exp_term_mul_nat (x : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * expTerm x (n+1) = x * expTerm x n := by
  unfold expTerm
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

theorem replica_mean_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ)^2 * expTerm x n) ((x^2+x) * Real.exp x) := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * expTerm x n) (x * Real.exp x) := by
    apply (hasSum_nat_add_iff' 1).1
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, exp_term_mul_nat] using
      (exp_term_sum x).mul_left x
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * ((n-1 : ℕ) : ℝ) * expTerm x n) (x^2 * Real.exp x) := by
    apply (hasSum_nat_add_iff' 2).1
    have he (n : ℕ) : ((n+2 : ℕ) : ℝ) * (((n+2)-1 : ℕ) : ℝ) * expTerm x (n+2) =
        x^2 * expTerm x n := by
      rw [show (n+2)-1=n+1 by omega, mul_comm (((n+2 : ℕ) : ℝ)), mul_assoc,
        show n+2 = (n+1)+1 by omega, exp_term_mul_nat, ← mul_assoc, mul_comm (((n+1 : ℕ) : ℝ)) x,
        mul_assoc, exp_term_mul_nat, ← mul_assoc, ← pow_two]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.reduceSub,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, he] using (exp_term_sum x).mul_left (x^2)
  convert h2.add h1 using 1
  · funext n
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, Nat.cast_succ]; ring
  · ring

private theorem odd_double_factorial_le (n : ℕ) : (2*n-1).doubleFactorial ≤ 2^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)-1=2*n+1 by omega, Nat.doubleFactorial_add_one, pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (2*n+1) * (2^n*n.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (2*(n+1)) * (2^n*n.factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem replica_even_exp_coefficient (V S : ℝ) (n : ℕ) :
    ((2*n-1).doubleFactorial : ℝ) * V^n * (S^(2*n) / ((2*n).factorial : ℝ)) =
      expTerm (V * S^2 / 2) n := by
  have h : (2*n).factorial = (2^n * n.factorial) * (2*n-1).doubleFactorial := by
    rcases n with _ | n
    · simp
    · have h := Nat.factorial_eq_mul_doubleFactorial (2*(n+1)-1)
      rw [show 2*(n+1)-1+1=2*(n+1) by omega, Nat.doubleFactorial_two_mul] at h
      exact h
  have hp : (0 : ℝ) < (2*n-1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold expTerm
  rw [h, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow, mul_pow]
  field_simp [hp.ne',hf.ne',show (0:ℝ) ≠ 2^n by positivity]

theorem replica_fluctuation_exp_coefficient (V S Q : ℝ) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hQ : 0 ≤ Q) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * Real.sqrt (Q * ((2*n-1).doubleFactorial : ℝ) * V^n) *
        expTerm S (n+1) ≤
      Real.sqrt Q * S * ((Real.sqrt (2*V)*S)^n / Real.sqrt n.factorial) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hs : (0 : ℝ) < Real.sqrt n.factorial := Real.sqrt_pos.2 hf
  have hdf : ((2*n-1).doubleFactorial : ℝ) ≤ (2 : ℝ)^n * n.factorial := by
    exact_mod_cast odd_double_factorial_le n
  have hrew : (Q * (2^n * (n.factorial : ℝ)) * V^n) =
      Q * ((2*V)^n * n.factorial) := by rw [mul_pow]; ring
  have hsqrt : Real.sqrt ((2*V)^n) = (Real.sqrt (2*V))^n := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ) * Real.sqrt (Q * (2^n * (n.factorial : ℝ)) * V^n) *
         expTerm S (n+1) := by
           apply mul_le_mul_of_nonneg_right _ (by unfold expTerm; positivity)
           gcongr
    _ = _ := by
      rw [hrew, Real.sqrt_mul hQ, Real.sqrt_mul (pow_nonneg (by positivity) _),
        hsqrt, expTerm, Nat.factorial_succ,
        Nat.cast_mul, pow_succ S, mul_pow]
      have hsq := Real.sq_sqrt hf.le
      field_simp [hf.ne', hs.ne', show ((n+1 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [hsq]
      ring

theorem replica_exp_split_coefficient (X Y : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), expTerm X j * expTerm Y (d-j)) = expTerm (X+Y) d := by
  rw [expTerm, add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hjf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hdf : (0 : ℝ) < (d-j).factorial := by exact_mod_cast Nat.factorial_pos (d-j)
  have hc : ((d.choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((d-j).factorial : ℝ) = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjd
  unfold expTerm
  field_simp [hf.ne', hjf.ne', hdf.ne']
  rw [← hc]
  ring

abbrev ReplicaDegreeWord (r d : ℕ) := Fin (d+1) × (Fin d → Fin r)

def replicaDegreeWordWeight {r d : ℕ} (X Y : ℝ) (p : ReplicaDegreeWord r d) : ℝ :=
  expTerm X p.1 * expTerm Y (d-p.1)

def replicaDegreeWordComplexWeight {r d : ℕ} (z w : ℂ) (p : ReplicaDegreeWord r d) : ℂ :=
  (z^(p.1 : ℕ) / (p.1 : ℕ).factorial) * (w^(d-p.1) / (d-p.1).factorial)

theorem replica_degree_word_weight_norm {r d : ℕ} (z w : ℂ) (p : ReplicaDegreeWord r d) :
    ‖replicaDegreeWordComplexWeight z w p‖ = replicaDegreeWordWeight ‖z‖ ‖w‖ p := by
  simp [replicaDegreeWordComplexWeight, replicaDegreeWordWeight, expTerm, norm_pow]

def replicaDegreeWordSlots {r d : ℕ} (f h : Fin r → Fin r × Fin r)
    (p : ReplicaDegreeWord r d) (i : Fin d) : Fin r × Fin r :=
  if (i : ℕ) < p.1 then f (p.2 i) else h (p.2 i)

private theorem ordered_factors_constant_split {R : Type*} [Monoid R] (A B : R)
    {d j : ℕ} (hj : j ≤ d) :
    orderedFactors (fun i : Fin d => if (i : ℕ) < j then A else B) = A^j*B^(d-j) := by
  induction d generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [orderedFactors]
  | succ d ih =>
    simp only [orderedFactors, List.ofFn_succ, List.prod_cons]
    cases j with
    | zero =>
      simp [List.ofFn_const, List.prod_replicate, pow_succ']
    | succ j =>
      have h : j ≤ d := by omega
      have ht (i : Fin d) : (i.succ : ℕ) < j+1 ↔ (i : ℕ) < j := by simp
      simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, ht, Nat.succ_sub_succ_eq_sub]
      rw [show (List.ofFn fun i : Fin d => if (i : ℕ) < j then A else B).prod = _ from ih h,
        pow_succ', mul_assoc]

/-- The finite term of bidegree `(j,d-j)` is the sum over its actual
ordered choices of slots. Multiplication order is retained. -/
theorem replica_degree_word_product {R : Type*} [Semiring R] {r d : ℕ}
    (F H : Fin r → R) (j : Fin (d+1)) :
    (∑ A : Fin d → Fin r, orderedFactors (fun i : Fin d => if (i : ℕ) < j then F (A i) else H (A i))) =
      (∑ a, F a)^(j : ℕ) * (∑ a, H a)^(d-j) := by
  classical
  rw [← product_of_position_sums (fun i : Fin d => fun a : Fin r =>
    if (i : ℕ) < j then F a else H a)]
  have h (i : Fin d) : (∑ a : Fin r, if (i : ℕ) < j then F a else H a) =
      if (i : ℕ) < j then (∑ a, F a) else ∑ a, H a := by
    split <;> simp_all
  simp_rw [h]
  exact ordered_factors_constant_split _ _ (Nat.le_of_lt_succ j.isLt)

/-- Summing absolute weights charges one term per physical slot of a word.
The number of source banks inside each slot does not enter the radius. -/
theorem replica_degree_word_weight_sum (r d : ℕ) (X Y : ℝ) :
    (∑ p : ReplicaDegreeWord r d, replicaDegreeWordWeight X Y p) =
      expTerm ((r : ℝ)*(X+Y)) d := by
  rw [Fintype.sum_prod_type]
  simp only [replicaDegreeWordWeight, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => expTerm X j * expTerm Y (d-j)),
    replica_exp_split_coefficient]
  unfold expTerm
  rw [mul_pow, mul_div_assoc]

theorem replica_degree_word_majorant (r : ℕ) {X Y P : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : 0 ≤ P) :
    HasSum (fun p : Σ d, ReplicaDegreeWord r d => replicaDegreeWordWeight X Y p.2 * P^p.1)
      (Real.exp (P*r*(X+Y))) := by
  let W (p : Σ d, ReplicaDegreeWord r d) := replicaDegreeWordWeight X Y p.2 * P^p.1
  have hW (p) : 0 ≤ W p := by dsimp [W, replicaDegreeWordWeight, expTerm]; positivity
  have hsum (d : ℕ) : (∑' v : ReplicaDegreeWord r d, W ⟨d,v⟩) = expTerm (P*r*(X+Y)) d := by
    rw [tsum_fintype]
    change (∑ v : ReplicaDegreeWord r d, replicaDegreeWordWeight X Y v * P^d) = _
    rw [← Finset.sum_mul, replica_degree_word_weight_sum]
    unfold expTerm
    rw [mul_assoc P]
    simp only [mul_pow]
    ring
  have hWs : Summable W := by
    apply (summable_sigma_of_nonneg hW).2
    exact ⟨fun d => (hasSum_fintype _).summable, by simp_rw [hsum]; exact (exp_term_sum _).summable⟩
  change HasSum W _
  suffices he : (∑' p, W p) = Real.exp (P*r*(X+Y)) from he ▸ hWs.hasSum
  rw [hWs.tsum_sigma' (fun d => (hasSum_fintype _).summable)]
  simp_rw [hsum]
  exact (exp_term_sum _).tsum_eq

theorem replica_degree_word_norm_le {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R]
    {r d : ℕ} (F H : Fin r → R) (z w : ℂ) (p : ReplicaDegreeWord r d) (P : ℝ)
    (hF : ∀ i, ‖F i‖ ≤ P) (hH : ∀ i, ‖H i‖ ≤ P) :
    ‖replicaDegreeWordComplexWeight z w p •
        orderedFactors (fun i : Fin d => if (i : ℕ) < p.1 then F (p.2 i) else H (p.2 i))‖ ≤
      replicaDegreeWordWeight ‖z‖ ‖w‖ p * P^d := by
  let M (i : Fin d) := if (i : ℕ) < p.1 then F (p.2 i) else H (p.2 i)
  change ‖replicaDegreeWordComplexWeight z w p • orderedFactors M‖ ≤ _
  refine (norm_smul_le _ _).trans ?_
  rw [replica_degree_word_weight_norm]
  apply mul_le_mul_of_nonneg_left _ (by unfold replicaDegreeWordWeight expTerm; positivity)
  calc
    ‖orderedFactors M‖ ≤ ∏ i, ‖M i‖ := by
      simpa [orderedFactors, List.map_ofFn, List.prod_ofFn] using (List.ofFn M).norm_prod_le
    _ ≤ ∏ _i : Fin d, P := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      unfold M
      split <;> first | apply hF | apply hH
    _ = _ := by simp

set_option maxHeartbeats 1400000 in
/-- The two exponentials expand in the fixed ordered words, grouped by
total degree. Absolute summability permits the grouping. -/
theorem replica_ordered_exponential_words {R : Type*} [NormedRing R] [NormOneClass R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {r : ℕ} (F H : Fin r → R) (z w : ℂ) :
    HasSum (fun p : Σ d, ReplicaDegreeWord r d =>
      replicaDegreeWordComplexWeight z w p.2 •
        orderedFactors (fun i : Fin p.1 => if (i : ℕ) < p.2.1 then F (p.2.2 i) else H (p.2.2 i)))
      (exp (z • ∑ i, F i) * exp (w • ∑ i, H i)) := by
  let T (p : Σ d, ReplicaDegreeWord r d) :=
    replicaDegreeWordComplexWeight z w p.2 •
      orderedFactors (fun i : Fin p.1 => if (i : ℕ) < p.2.1 then F (p.2.2 i) else H (p.2.2 i))
  let P := (∑ i, ‖F i‖) + (∑ i, ‖H i‖)
  let W (p : Σ d, ReplicaDegreeWord r d) := replicaDegreeWordWeight ‖z‖ ‖w‖ p.2 * P^p.1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hWs : Summable W := (replica_degree_word_majorant r (norm_nonneg z) (norm_nonneg w) hP).summable
  have hnorm (p : Σ d, ReplicaDegreeWord r d) : ‖T p‖ ≤ W p := by
    have hnormF (i : Fin r) : ‖F i‖ ≤ P := by
      refine (Finset.single_le_sum (fun j _ => norm_nonneg (F j)) (Finset.mem_univ i)).trans ?_
      dsimp [P]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hnormH (i : Fin r) : ‖H i‖ ≤ P := by
      refine (Finset.single_le_sum (fun j _ => norm_nonneg (H j)) (Finset.mem_univ i)).trans ?_
      dsimp [P]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact replica_degree_word_norm_le F H z w p.2 P hnormF hnormH
  have ht := (hWs.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm).of_norm
  have hexp (A : R) (c : ℂ) :
      HasSum (fun j : ℕ => (c^j / j.factorial) • A^j) (exp (c • A)) ∧
        Summable (fun j : ℕ => ‖(c^j / j.factorial) • A^j‖) := by
    have h (j : ℕ) : (j.factorial⁻¹ : ℂ) • (c • A)^j = (c^j / j.factorial) • A^j := by
      rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
    constructor
    · simpa only [h] using exp_series_hasSum_exp' (𝕂 := ℂ) (c • A)
    · simpa only [h] using norm_expSeries_summable' (𝕂 := ℂ) (c • A)
  let A := ∑ i, F i
  let B := ∑ i, H i
  let X (j : ℕ) : R := (z^j / j.factorial) • A^j
  let Y (j : ℕ) : R := (w^j / j.factorial) • B^j
  have hxy := (hexp A z).1.summable.tsum_mul_tsum_eq_tsum_sum_range
    (hexp B w).1.summable (summable_mul_of_summable_norm (hexp A z).2 (hexp B w).2)
  change ((∑' j, X j) * ∑' j, Y j) = ∑' d, ∑ j ∈ Finset.range (d+1), X j * Y (d-j) at hxy
  rw [(hexp A z).1.tsum_eq, (hexp B w).1.tsum_eq] at hxy
  change HasSum T _
  suffices he : (∑' p, T p) = exp (z • A) * exp (w • B) from he ▸ ht.hasSum
  rw [hxy, ht.tsum_sigma' (fun d => (hasSum_fintype _).summable)]
  congr 1
  funext d
  rw [tsum_fintype, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun j => X j * Y (d-j))]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ v : Fin d → Fin r, replicaDegreeWordComplexWeight z w (r := r) (j,v) •
    orderedFactors (fun i : Fin d => if (i : ℕ) < j then F (v i) else H (v i))) = X j * Y (d-j)
  simp only [replicaDegreeWordComplexWeight, ← Finset.smul_sum, replica_degree_word_product,
    X,Y,A,B, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  exact mul_comm _ _

theorem replica_fluctuation_exp_series (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ => x^n / Real.sqrt n.factorial) ∧
      (∑' n : ℕ, x^n / Real.sqrt n.factorial) ≤ Real.sqrt 2 * Real.exp (x^2) := by
  let F (n : ℕ) := x^n / Real.sqrt n.factorial
  have hF (n) : 0 ≤ F n := by dsimp [F]; positivity
  let u (n : ℕ) := (Real.sqrt (1/2))^n
  let w (n : ℕ) := (Real.sqrt 2*x)^n / Real.sqrt n.factorial
  have hu (n) : (u n)^2 = (1/2)^n := by
    dsimp [u]
    rw [← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hw (n) : (w n)^2 = expTerm (2*x^2) n := by
    dsimp [w, expTerm]
    rw [div_pow, ← pow_mul, mul_comm n, pow_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity)]
  have hprod (n) : u n * w n = F n := by
    dsimp [u,w,F]
    rw [← mul_div_assoc, ← mul_pow]
    rw [show Real.sqrt (1/2) * (Real.sqrt 2*x) = x by
      rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
      norm_num]
  have hgeo : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) using 1
    norm_num
  have bound (N : ℕ) : ∑ n ∈ Finset.range N, F n ≤ Real.sqrt 2 * Real.exp (x^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u w
    simp only [hprod, hu, hw] at h
    have hgeo' := hgeo.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
    rw [hgeo.tsum_eq] at hgeo'
    have hexp := exp_term_sum (2*x^2)
    have hexp' := hexp.summable.sum_le_tsum (Finset.range N) (fun n _ => by dsimp [expTerm]; positivity)
    rw [hexp.tsum_eq] at hexp'
    have hab := h.trans (mul_le_mul hgeo' hexp' (Finset.sum_nonneg fun n _ => by dsimp [expTerm]; positivity)
      (by norm_num : (0 : ℝ) ≤ 2))
    have he : (Real.sqrt 2 * Real.exp (x^2))^2 = 2 * Real.exp (2*x^2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), pow_two, ← Real.exp_add]
      congr 2
      ring
    rw [← he] at hab
    exact le_of_pow_le_pow_left₀ (by omega : (2 : ℕ) ≠ 0) (by positivity) hab
  exact ⟨summable_of_sum_range_le hF bound, Real.tsum_le_of_sum_range_le hF bound⟩

def replicaMeanDegree (V P : ℝ) (d : ℕ) : ℝ :=
  if d % 2 = 0 then P * ((d/2 : ℕ) : ℝ)^2 * ((d-1).doubleFactorial : ℝ) * V^(d/2) else 0

def replicaFluctuationDegree (V Q : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => ((d+1 : ℕ) : ℝ) * Real.sqrt (Q * ((2*d-1).doubleFactorial : ℝ) * V^d)

theorem replica_mean_degree_nonneg {V P : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (d : ℕ) :
    0 ≤ replicaMeanDegree V P d := by
  unfold replicaMeanDegree
  split <;> positivity

theorem replica_fluctuation_degree_nonneg (V Q : ℝ) (d : ℕ) :
    0 ≤ replicaFluctuationDegree V Q d := by
  cases d <;> unfold replicaFluctuationDegree <;> positivity

/-- The degree envelope of the physical word estimates has a finite
exponential budget, valid for every replica count and coefficient radius. -/
theorem replica_degree_price_sum {V P Q S : ℝ} (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) :
    let F (d : ℕ) := expTerm S d * (replicaMeanDegree V P d + replicaFluctuationDegree V Q d)
    let x := V*S^2/2
    Summable F ∧ (∑' d, F d) ≤
      P * ((x^2+x)*Real.exp x) + Real.sqrt (2*Q) * S * Real.exp (2*V*S^2) := by
  let x := V*S^2/2
  let M (d : ℕ) := expTerm S d * replicaMeanDegree V P d
  let C (d : ℕ) := expTerm S d * replicaFluctuationDegree V Q d
  have hM : HasSum M (P * ((x^2+x)*Real.exp x)) := by
    have hEven (d : ℕ) : M (2*d) = P * ((d : ℝ)^2 * expTerm x d) := by
      have h := replica_even_exp_coefficient V S d
      have hp : (2*d) % 2 = 0 := by omega
      have hd : (2*d)/2 = d := by omega
      dsimp [M, replicaMeanDegree]
      rw [if_pos hp, hd]
      change _ = P * ((d : ℝ)^2 * expTerm (V*S^2/2) d)
      rw [← h]
      unfold expTerm
      ring
    have hOdd (d : ℕ) : M (2*d+1) = 0 := by simp [M, replicaMeanDegree]
    have he : HasSum (fun d => M (2*d)) (P * ((x^2+x)*Real.exp x)) := by
      simp_rw [hEven]
      exact (replica_mean_exp_series x).mul_left P
    have ho : HasSum (fun d => M (2*d+1)) 0 := by simp [hOdd]
    simpa only [add_zero] using he.even_add_odd ho
  let y := Real.sqrt (2*V)*S
  let U (d : ℕ) := Real.sqrt Q * S * (y^d / Real.sqrt d.factorial)
  have hU₀ := replica_fluctuation_exp_series y (by dsimp [y]; positivity)
  have hU : Summable U := hU₀.1.mul_left _
  have hC0 : C 0 = 0 := by simp [C, replicaFluctuationDegree]
  have hCpos (d : ℕ) : 0 ≤ C d :=
    mul_nonneg (by unfold expTerm; positivity) (replica_fluctuation_degree_nonneg V Q d)
  have hdom (d : ℕ) : C (d+1) ≤ U d := by
    simpa only [C,U,y,replicaFluctuationDegree,mul_assoc,mul_left_comm,mul_comm] using
      replica_fluctuation_exp_coefficient V S Q hV hS hQ d
  have hCs : Summable (fun d => C (d+1)) := hU.of_nonneg_of_le (fun d => hCpos _) hdom
  have hC : Summable C := (summable_nat_add_iff 1).1 hCs
  have hCsum : (∑' d, C d) ≤ Real.sqrt (2*Q) * S * Real.exp (2*V*S^2) := by
    rw [← hC.sum_add_tsum_nat_add 1, Finset.sum_range_one, hC0, zero_add]
    refine (hCs.tsum_le_tsum hdom hU).trans ?_
    rw [show (∑' d, U d) = Real.sqrt Q * S * (∑' d, y^d / Real.sqrt d.factorial) by
      simp only [U, tsum_mul_left]]
    refine (mul_le_mul_of_nonneg_left hU₀.2 (by positivity)).trans_eq ?_
    have hy : y^2 = 2*V*S^2 := by dsimp [y]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hy, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  change Summable (fun d => expTerm S d * (replicaMeanDegree V P d + replicaFluctuationDegree V Q d)) ∧ _
  simp_rw [mul_add]
  change Summable (M+C) ∧ (∑' d, (M+C) d) ≤ _
  refine ⟨hM.summable.add hC, ?_⟩
  change (∑' d, (M d + C d)) ≤ _
  rw [hM.summable.tsum_add hC, hM.tsum_eq]
  exact add_le_add (le_refl _) hCsum

theorem physical_syk_slot_comparison_integrable {n m r d : ℕ} (a b : Fin d → Fin r)
    (J Jhat : ℝ) :
    Integrable (fun g =>
      (physicalSYKSlotWord a b J Jhat g).trace -
        physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat) (physicalSYKDraw n m) := by
  letI : IsProbabilityMeasure (physicalSYKDraw n m) := by
    unfold physicalSYKDraw
    infer_instance
  exact (physical_syk_coloured_word_integrable J Jhat (fun i => .inr (a i,b i))).sub (integrable_const _)

theorem physical_syk_slot_absolute_comparison {n m r d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a b : Fin d → Fin r) (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q) :
    let μ := physicalSYKDraw n m
    let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
    let P := 64 / ((2 * min n m : ℕ) : ℝ)
    let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
    (∫ g, ‖(physicalSYKSlotWord a b J Jhat g).trace -
        physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat‖ ∂μ) ≤
      D * (replicaMeanDegree V P d + replicaFluctuationDegree V Q d) := by
  let μ := physicalSYKDraw n m
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, physicalSYKDraw]
    infer_instance
  let V := ∑ b : physicalSYKLabels n m, physicalSYKVariance J Jhat b
  let P := 64 / ((2 * min n m : ℕ) : ℝ)
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let A (g : physicalSYKLabels n m → ℝ) := (physicalSYKSlotWord a b J Jhat g).trace
  let C := physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat
  let E := ∫ g, A g ∂μ
  have hA : Integrable A μ :=
    physical_syk_coloured_word_integrable J Jhat (fun i => .inr (a i,b i))
  have hCompare : ‖E-C‖ ≤ D * replicaMeanDegree V P d := by
    rcases Nat.even_or_odd d with he | ho
    · obtain ⟨k, hk⟩ := he
      have hk' : d = 2*k := by omega
      clear hk
      subst d
      have h := physical_syk_slot_mean_error hn hm a b J Jhat
      have hv : (2*k)/2 = k := by omega
      have hmod : (2*k) % 2 = 0 := by omega
      change ‖E-C‖ ≤ _
      refine h.trans_eq ?_
      simp only [replicaMeanDegree, hmod, if_true, hv, D,P,V]
      ring
    · have h := physical_syk_slot_odd_mean_zero (n := n) (m := m) ho a b J Jhat
      change E = 0 ∧ C = 0 at h
      have hmod : ¬d % 2 = 0 := by obtain ⟨k,hk⟩ := ho; omega
      simp [h.1,h.2,replicaMeanDegree,hmod]
  have hFluc : (∫ g, ‖A g-E‖ ∂μ) ≤ D * replicaFluctuationDegree V Q d := by
    cases d with
    | zero =>
      have h₀ (g) : A g = (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) := by
        simp [A, physicalSYKSlotWord, orderedFactors]
      have hE : E = (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) := by
        simp [E,h₀]
      simp [h₀,hE,replicaFluctuationDegree]
    | succ k =>
      have h := physical_syk_placement_word_absolute_fluctuation J Jhat Q hQ hvariance
        (fun i => .inr (a i,b i))
      refine h.trans_eq ?_
      simp only [replicaFluctuationDegree, D, V]
      ring
  change (∫ g, ‖A g-C‖ ∂μ) ≤ _
  have hi : Integrable (fun g => ‖A g-E‖) μ :=
    (hA.sub (integrable_const (μ := μ) E)).norm
  calc
    _ ≤ ∫ g, ‖A g-E‖+‖E-C‖ ∂μ := by
      refine integral_mono (physical_syk_slot_comparison_integrable a b J Jhat).norm
        (hi.add (integrable_const _)) (fun g => ?_)
      have h := norm_add_le (A g-E) (E-C)
      rwa [sub_add_sub_cancel] at h
    _ = (∫ g, ‖A g-E‖ ∂μ) + ‖E-C‖ := by
      rw [integral_add hi (integrable_const _), integral_const]
      simp
    _ ≤ _ := by
      exact (add_le_add hFluc hCompare).trans_eq (by ring)

/-- A summable majorant for the same random coefficients controls the
expectation of the supremum over all the time-dependent weights. -/
theorem replica_integral_sup_series_bound {Ω K I : Type*} [MeasurableSpace Ω] [Nonempty K]
    [Countable I] (μ : Measure Ω) (F : Ω → K → ℂ) (A : I → Ω → ℂ) (w : K → I → ℂ)
    (W e : I → ℝ) (hW : ∀ i, 0 ≤ W i) (he : ∀ i, 0 ≤ e i)
    (hw : ∀ t i, ‖w t i‖ ≤ W i) (hA : ∀ i, Integrable (A i) μ)
    (hE : ∀ i, (∫ g, ‖A i g‖ ∂μ) ≤ e i) (hs : Summable (fun i => W i * e i))
    (hF : ∀ g t, HasSum (fun i => w t i * A i g) (F g t))
    (hm : Measurable (fun g => ⨆ t, ‖F g t‖)) :
    Integrable (fun g => ⨆ t, ‖F g t‖) μ ∧
      (∫ g, ⨆ t, ‖F g t‖ ∂μ) ≤ ∑' i, W i * e i := by
  let f (i : I) (g : Ω) := W i * ‖A i g‖
  let M (g : Ω) := ∑' i, ENNReal.ofReal (f i g)
  let B := ∑' i, W i * e i
  have hf (i g) : 0 ≤ f i g := mul_nonneg (hW i) (norm_nonneg _)
  have hfi (i) : Integrable (f i) μ := (hA i).norm.const_mul _
  have hme (i) : AEMeasurable (fun g => ENNReal.ofReal (f i g)) μ :=
    (hfi i).aemeasurable.ennreal_ofReal
  have hM : AEMeasurable M μ := AEMeasurable.ennreal_tsum hme
  have hB : (∫⁻ g, M g ∂μ) ≤ ENNReal.ofReal B := by
    change (∫⁻ g, ∑' i, ENNReal.ofReal (f i g) ∂μ) ≤ ENNReal.ofReal (∑' i, W i * e i)
    rw [lintegral_tsum hme, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hW i) (he i)) hs]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi i) (Filter.Eventually.of_forall (hf i))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ g, W i * ‖A i g‖ ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hE i) (hW i)
  have hfinite : ∀ᵐ g ∂μ, M g < ⊤ := ae_lt_top' hM (hB.trans_lt ENNReal.ofReal_lt_top).ne
  have hpoint : ∀ᵐ g ∂μ, 0 ≤ (⨆ t, ‖F g t‖) ∧ (⨆ t, ‖F g t‖) ≤ (M g).toReal := by
    filter_upwards [hfinite] with g hg
    have hsum : Summable fun i => f i g := by
      have h : (∑' i, ((f i g).toNNReal : ℝ≥0∞)) ≠ ⊤ := hg.ne
      simpa only [Real.coe_toNNReal, hf] using
        ENNReal.tsum_coe_ne_top_iff_summable_coe.1 h
    have hval : (M g).toReal = ∑' i, f i g := by
      change (∑' i, ENNReal.ofReal (f i g)).toReal = _
      rw [← ENNReal.ofReal_tsum_of_nonneg (hf · g) hsum,
        ENNReal.toReal_ofReal (tsum_nonneg (hf · g))]
    have hbound (t) : ‖F g t‖ ≤ (M g).toReal := by
      rw [hval, ← (hF g t).tsum_eq]
      have hdom (i) : ‖w t i * A i g‖ ≤ f i g := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hw t i) (norm_nonneg _)
      exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom)).trans
        ((hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom).tsum_le_tsum hdom hsum)
    have hb : BddAbove (Set.range (fun t => ‖F g t‖)) := ⟨_, by
      rintro _ ⟨t,rfl⟩
      exact hbound t⟩
    exact ⟨(norm_nonneg (F g (Classical.choice ‹Nonempty K›))).trans (le_ciSup hb _), ciSup_le hbound⟩
  let D (g : Ω) := ⨆ t, ‖F g t‖
  have hD : ∀ᵐ g ∂μ, ENNReal.ofReal (D g) ≤ M g := by
    filter_upwards [hpoint, hfinite] with g hg hg'
    exact (ENNReal.ofReal_le_ofReal hg.2).trans_eq (ENNReal.ofReal_toReal hg'.ne)
  have hlin : (∫⁻ g, ENNReal.ofReal (D g) ∂μ) ≤ ENNReal.ofReal B :=
    (lintegral_mono_ae hD).trans hB
  have hi : Integrable D μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ g, ‖D g‖ₑ ∂μ) < ⊤
    refine (le_of_eq (lintegral_congr_ae ?_)).trans_lt (hlin.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hpoint] with g hg
    rw [Real.enorm_eq_ofReal hg.1]
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hpoint.mono fun _ h => h.1)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i => mul_nonneg (hW i) (he i))).1 hlin

#print axioms replica_mean_exp_series
#print axioms replica_even_exp_coefficient
#print axioms replica_fluctuation_exp_coefficient
#print axioms replica_exp_split_coefficient
#print axioms replica_degree_word_weight_sum
#print axioms replica_degree_word_weight_norm
#print axioms replica_degree_word_product
#print axioms replica_ordered_exponential_words
#print axioms replica_degree_price_sum
#print axioms physical_syk_slot_absolute_comparison
#print axioms replica_fluctuation_exp_series
#print axioms replica_integral_sup_series_bound

end SixBirdsBH.Replica
