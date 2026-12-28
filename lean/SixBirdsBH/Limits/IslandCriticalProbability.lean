import SixBirdsBH.Limits.IslandCriticalGraphs
import SixBirdsBH.Limits.IslandCriticalLimit

/-! The exact critical-cut probability on the uniform isotropic-subspace
carrier, obtained by normalizing the two independently counted finite sets. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.IslandCriticalProbability
open OrderingCutDistribution OrderingProductLimit OrderingIsotropic OrderingLocalCounts
open IslandCriticalGraphs IslandCriticalLimit

private theorem qFactorial_step (q k : ℕ) :
    qFactorial q (k+1) = qFactorial q k * ((q : ℝ)^(k+1)-1) :=
  Finset.prod_range_succ _ k

private theorem four_power (k : ℕ) : (4 : ℝ)^k = 2^(2*k) := by
  rw [show (4 : ℝ) = 2^2 by norm_num, pow_mul]

private theorem factorial_four (k : ℕ) :
    qFactorial 4 k = (2 : ℝ)^(k*(k+1)) * aProd k := by
  induction k with
  | zero => simp [qFactorial]
  | succ k ih =>
    rw [qFactorial_step, ih, aProd_succ, inv_pow, Nat.cast_ofNat]
    have he : (k+1)*(k+1+1) = k*(k+1)+2*(k+1) := by ring
    rw [he, pow_add (2 : ℝ) (k*(k+1)), ← four_power]
    field_simp [show (4 : ℝ)^(k+1) ≠ 0 by positivity]

private theorem factorial_two_even (h : ℕ) :
    qFactorial 2 (2*h) = (2 : ℝ)^(h*(2*h+1)) * cProd (2*h) := by
  induction h with
  | zero => simp [qFactorial]
  | succ h ih =>
    rw [show 2*(h+1) = 2*h+1+1 by omega, qFactorial_step, qFactorial_step, ih,
      cProd_succ (2*h+1), cProd_succ (2*h), Nat.cast_ofNat, inv_pow, inv_pow]
    have he : (h+1)*(2*h+1+1+1) = h*(2*h+1)+(2*h+1)+(2*h+1+1) := by ring
    rw [he, pow_add (2 : ℝ) (h*(2*h+1)+(2*h+1)), pow_add (2 : ℝ) (h*(2*h+1))]
    field_simp [show (2 : ℝ)^(2*h+1) ≠ 0 by positivity,
      show (2 : ℝ)^(2*h+1+1) ≠ 0 by positivity]

private theorem frame_factors (h m : ℕ) :
    (∏ j ∈ Finset.range h, (((4 : ℕ)^(h+m) / 2^(2*j) - 1) * (4^(h+m) / 2^(2*j+1)))) =
    ∏ i ∈ Finset.range h, ((4^(m+i+1) - 1) * 2^(2*(m+i)+1)) := by
  rw [← Finset.prod_range_reflect (fun i => (4^(m+i+1)-1)*2^(2*(m+i)+1)) h]
  apply Finset.prod_congr rfl
  intro j hj
  have hjh := Finset.mem_range.mp hj
  have hEven : 4^(h+m) = (2 : ℕ)^(2*j) * 4^(m+(h-1-j)+1) := by
    simp only [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hOdd : 4^(h+m) = (2 : ℕ)^(2*j+1) * 2^(2*(m+(h-1-j))+1) := by
    simp only [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
    congr 1
    omega
  congr 1
  · rw [hEven, Nat.mul_div_cancel_left _ (by positivity)]
  · rw [hOdd, Nat.mul_div_cancel_left _ (by positivity)]

private theorem frame_factorial (h m : ℕ) :
    (∏ i ∈ Finset.range h, (((4 : ℝ)^(m+i+1) - 1) * 2^(2*(m+i)+1))) *
      qFactorial 4 m = (2 : ℝ)^(h*(2*m+h)) * qFactorial 4 (h+m) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, show h+1+m = h+m+1 by omega, qFactorial_step,
      show (h+1)*(2*m+(h+1)) = h*(2*m+h)+(2*(m+h)+1) by ring,
      pow_add (2 : ℝ) (h*(2*m+h)), Nat.cast_ofNat, show h+m+1 = m+h+1 by omega]
    linear_combination ((4 : ℝ)^(m+h+1)-1) * 2^(2*(m+h)+1) * ih

/-- At physical width `2*h+m` and cut `h+m`, the fraction of critical-rank
isotropic subspaces with injective hole projection is the manuscript product. -/
theorem critical_transverse_fraction {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] (h m : ℕ)
    (hB : Fintype.card B = h) (hR : Fintype.card R = h+m) :
    (Fintype.card (TransverseIsotropic R B) : ℝ) /
      (Fintype.card (IsoSubspace (R ⊕ B) (2*h)) : ℝ) = criticalSuccess h m := by
  classical
  have hframe : (Fintype.card (TransverseIsotropic R B) : ℝ) * qFactorial 4 m =
      (2 : ℝ)^(h*(2*m+h)) * qFactorial 4 (h+m) := by
    rw [critical_transverse_card, hB, hR, frame_factors, Nat.cast_prod]
    convert frame_factorial h m using 2
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < (4 : ℕ)))]
    push_cast
    rfl
  have hden : 0 < criticalDenominator h m := by
    exact (div_pos A_pos (aProd_pos h)).trans_le (criticalDenominator_bounds h m).1
  rw [isotropic_subspace_card, Fintype.card_sum, hR, hB,
    show h+m+h = 2*h+m by omega, isotropicCount_real _ _ (by omega),
    show 2*h+m-2*h = m by omega, div_div_eq_mul_div, ← mul_assoc, hframe,
    factorial_two_even, factorial_four (2*h+m), factorial_four (h+m),
    criticalDenominator_split, criticalSuccess]
  have hpow : (h+m)*(h+m+1) + h*(2*m+h) + h*(2*h+1) =
      (2*h+m)*(2*h+m+1) := by ring
  rw [← hpow, pow_add (2 : ℝ) ((h+m)*(h+m+1) + h*(2*m+h)),
    pow_add (2 : ℝ) ((h+m)*(h+m+1))]
  field_simp [(aProd_pos (h+m)).ne', hden.ne']

#print axioms critical_transverse_fraction

end SixBirdsBH.Limits.IslandCriticalProbability
