import SixBirdsBH.Replica.SynchronizedReplicaTrace
import Mathlib.Analysis.SpecificLimits.Normed

/-! Absolute convergence of the fixed-regulator heat series on the
joint Wick trace. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

private theorem synchronized_trace_word_even_bound {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (l : List (Fin c)) (m : ℕ)
    (h : l.length = 2*m) :
    synchronizedTrace Q (synchronizedPolynomialWord l) ≤ (Nat.doubleFactorial (2*m-1) : ℝ) := by
  rw [synchronized_trace_word]
  unfold synchronizedMixedMoment
  let f (p : SynchronizedPairing l.length) :=
    if synchronizedPairMatches p l.get then
      ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
        Q (synchronizedPairColour p l.get e.1) (synchronizedPairColour p l.get e.2)
    else 0
  have hF (p : SynchronizedPairing l.length) : f p ≤ 1 := by
    unfold f
    split
    · exact Finset.prod_le_one (fun _ _ => (hQ _ _).1) (fun _ _ => (hQ _ _).2)
    · exact zero_le_one
  have hf (u : List (SynchronizedPairing l.length)) : (u.map f).sum ≤ (u.length : ℝ) := by
    induction u with
    | nil => simp
    | cons p u ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith [hF p]
  exact (hf _).trans_eq (by rw [List.length_attach,replica_pairing_count m _ (by simpa using h)])

private theorem synchronized_trace_word_odd_length {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (l : List (Fin c)) (hl : Odd l.length) :
    synchronizedTrace Q (synchronizedPolynomialWord l) = 0 := by
  rw [synchronized_trace_word]
  have he : (replicaPairings (List.finRange l.length)).attach = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p _
    have hc := Fintype.card_congr (replicaPairingEndpoints p.val p.property)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
    obtain ⟨m,hm⟩ := hl
    omega
  unfold synchronizedMixedMoment
  simp [he]

theorem synchronized_trace_odd_power_zero {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (w : Fin c → ℝ) (k : ℕ) (hk : Odd k) :
    synchronizedTrace Q ((∑ a, w a • FreeAlgebra.ι ℝ a)^k) = 0 := by
  rw [synchronized_trace_weighted_power_as_words]
  apply Finset.sum_eq_zero
  intro l _
  rw [synchronized_weighted_word,map_smul,synchronized_trace_word_odd_length Q _
    (by simpa using hk),smul_zero]

theorem synchronized_trace_even_power_le {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (w : Fin c → ℝ) (m : ℕ) :
    synchronizedTrace Q ((∑ a, w a • FreeAlgebra.ι ℝ a)^(2*m)) ≤
      (∑ a, |w a|)^(2*m) * (Nat.doubleFactorial (2*m-1) : ℝ) := by
  classical
  rw [synchronized_trace_weighted_power_as_words]
  let D : ℝ := Nat.doubleFactorial (2*m-1)
  let T (l : Fin (2*m) → Fin c) := synchronizedTrace Q (synchronizedPolynomialWord (List.ofFn l))
  let C (l : Fin (2*m) → Fin c) := ((List.ofFn l).map w).prod
  have hC : ∑ l : Fin (2*m) → Fin c, |C l| = (∑ a, |w a|)^(2*m) := by
    simp only [C,List.map_ofFn,List.prod_ofFn,Function.comp_def,Finset.abs_prod]
    calc
      _ = ∏ _i : Fin (2*m), ∑ a : Fin c, |w a| :=
        (Fintype.prod_sum (fun (_ : Fin (2*m)) a => |w a|)).symm
      _ = _ := by simp
  simp_rw [synchronized_weighted_word,map_smul,smul_eq_mul]
  change (∑ l, C l*T l) ≤ _
  calc
    _ ≤ ∑ l, |C l| * D := by
      apply Finset.sum_le_sum
      intro l _
      have hT : 0 ≤ T l := synchronized_trace_word_nonneg Q (fun i j => (hQ i j).1) _
      have hD : T l ≤ D := synchronized_trace_word_even_bound Q hQ _ m (by simp)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hT).trans
        (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,hC]

/-- Every linear combination of the synchronized fields has an
absolutely convergent exponential trace at a fixed regulator. -/
theorem synchronized_trace_heat_summable {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (w : Fin c → ℝ) :
    Summable (fun k : ℕ => synchronizedTrace Q ((∑ a, w a • FreeAlgebra.ι ℝ a)^k) /
      (k.factorial : ℝ)) := by
  let C := ∑ a, |w a|
  let X : SynchronizedAlgebra c := ∑ a, w a • FreeAlgebra.ι ℝ a
  change Summable (fun k : ℕ => synchronizedTrace Q (X^k)/(k.factorial : ℝ))
  apply Summable.even_add_odd
  · apply (Real.summable_pow_div_factorial (C^2/2)).of_nonneg_of_le
    · intro m
      exact div_nonneg (synchronized_trace_weighted_power_nonneg Q (fun i j => (hQ i j).1) w _) (by positivity)
    · intro m
      have h₀ : (0 : ℝ) < ((2*m).factorial : ℝ) := by positivity
      have h₁ : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hb := synchronized_trace_even_power_le Q hQ w m
      apply (div_le_div_iff₀ h₀ h₁).2
      have he : (((2*m).factorial : ℕ) : ℝ) =
          (2 : ℝ)^m * (m.factorial : ℝ) * (Nat.doubleFactorial (2*m-1) : ℝ) := by
        cases m with
        | zero => norm_num [Nat.doubleFactorial]
        | succ m =>
          have h := Nat.factorial_eq_mul_doubleFactorial (2*(m+1)-1)
          have hr : 2*(m+1)-1+1 = 2*(m+1) := by omega
          rw [hr,Nat.doubleFactorial_two_mul] at h
          exact_mod_cast h
      rw [he,div_pow, ← pow_mul]
      calc
        _ ≤ (C^(2*m)*(Nat.doubleFactorial (2*m-1) : ℝ))*(m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hb h₁.le
        _ = _ := by
          field_simp [show (2 : ℝ)^m ≠ 0 by positivity]
  · have h (m : ℕ) : synchronizedTrace Q (X^(2*m+1)) = 0 :=
      synchronized_trace_odd_power_zero Q w _ ⟨m,by omega⟩
    simp only [h,zero_div,summable_zero]

#print axioms synchronized_trace_odd_power_zero
#print axioms synchronized_trace_even_power_le
#print axioms synchronized_trace_heat_summable

end SixBirdsBH.Replica
