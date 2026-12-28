import SixBirdsBH.Replica.CanonicalQHermiteMean

/-! The three-term recurrence for the continuous q-Hermite polynomials
with the same finite-q spectral weight and coefficient normalization. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private theorem q_choose_two_step {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n j : ℕ) :
    canonicalQChoose q (n+2) (j+1) = canonicalQChoose q (n+1) (j+1) +
      canonicalQChoose q (n+1) j - (1-q^(n+1))*canonicalQChoose q n j := by
  rw [canonical_q_pascal h₀ h₁ (n+1) j]
  have h : (1-q^(n+1-j))*canonicalQChoose q (n+1) j =
      (1-q^(n+1))*canonicalQChoose q n j := by
    by_cases hj : j ≤ n
    · have hP (k : ℕ) := (canonical_q_pochhammer_prefix_pos h₀ h₁ k).ne'
      have hNZ : 1-q^(n-j+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by omega))).ne'
      unfold canonicalQChoose
      rw [if_pos (by omega : j ≤ n+1),if_pos hj,
        show n+1-j = n-j+1 by omega,canonical_q_pochhammer_prefix_succ q n,
        canonical_q_pochhammer_prefix_succ q (n-j)]
      field_simp [hP,hNZ]
    · by_cases he : j = n+1
      · simp [he,canonicalQChoose]
      · simp [canonicalQChoose,hj,show ¬j ≤ n+1 by omega]
  nlinarith only [h]

def canonicalCircleQPosition {T : ℝ} (θ : AddCircle T) : ℂ := fourier 1 θ + fourier (-1) θ

theorem canonical_q_hermite_circle_zero {T : ℝ} (lam : ℝ) (θ : AddCircle T) :
    canonicalCircleQHermite lam 0 θ = 1 := by
  simp [canonicalCircleQHermite,canonicalQChoose,canonicalQPochhammerPrefix]

theorem canonical_q_hermite_circle_one {T : ℝ} (lam : ℝ) (hlam : 0 < lam) (θ : AddCircle T) :
    canonicalCircleQHermite lam 1 θ = canonicalCircleQPosition θ := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp := (canonical_q_pochhammer_prefix_pos hq₀ hq₁ 1).ne'
  unfold canonicalCircleQHermite canonicalCircleQPosition
  change (∑ j ∈ range 2, (canonicalQChoose q 1 j : ℂ)*fourier (1-2*(j : ℤ)) θ) = _
  rw [sum_range_succ]
  norm_num [canonicalQChoose,canonicalQPochhammerPrefix,canonicalHeatQ,show 1-q ≠ 0 by linarith]

theorem canonical_q_hermite_circle_recurrence {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (θ : AddCircle T) (n : ℕ) :
    canonicalCircleQPosition θ*canonicalCircleQHermite lam (n+1) θ =
      canonicalCircleQHermite lam (n+2) θ +
        (1-(canonicalHeatQ lam : ℂ)^(n+1))*canonicalCircleQHermite lam n θ := by
  let q := canonicalHeatQ lam
  let χ (j : ℤ) := fourier j θ
  let a (m j : ℕ) := (canonicalQChoose q m j : ℂ)
  let H (m : ℕ) := canonicalCircleQHermite lam m θ
  let S (g : ℕ → ℂ) := ∑ j ∈ range (n+2), g j*χ ((n : ℤ)-2*j)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha (m : ℕ) : a m 0 = 1 := by simp [a,canonical_q_choose_zero hq₀ hq₁]
  have hzero (m : ℕ) : a m (m+1) = 0 := by simp [a,canonicalQChoose]
  have hstep (j : ℕ) : a (n+1) (j+1)+a (n+1) j =
      a (n+2) (j+1)+(1-(q : ℂ)^(n+1))*a n j := by
    have h := q_choose_two_step hq₀ hq₁ n j
    have he : a (n+2) (j+1) = a (n+1) (j+1)+a (n+1) j - (1-(q : ℂ)^(n+1))*a n j := by
      unfold a
      exact_mod_cast h
    rw [he]
    ring
  have hχ (m h : ℤ) : χ (m+h) = χ m*χ h := fourier_add
  have hsumShift (m : ℕ) (h : ℤ) : χ h*H m = ∑ j ∈ range (m+1), a m j*χ (h+m-2*j) := by
    unfold H canonicalCircleQHermite
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm,← hχ]
    congr 2
    ring
  have hplus : χ 1 * H (n+1) = S (fun j => a (n+1) (j+1)) + χ (n+2) := by
    rw [hsumShift, sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,ha,one_mul,mul_zero,sub_zero]
    unfold S
    rw [sum_range_succ (fun j : ℕ => a (n+1) (j+1)*χ ((n : ℤ)-2*j)) (n+1), hzero,zero_mul,add_zero]
    rw [show (1 : ℤ)+((n : ℤ)+1) = n+2 by ring]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 2
    ring
  have hminus : χ (-1)*H (n+1) = S (a (n+1)) := by
    rw [hsumShift]
    unfold S
    apply sum_congr rfl
    intro j _
    congr 2
    push_cast
    ring
  have hbig : H (n+2) = S (fun j => a (n+2) (j+1)) + χ (n+2) := by
    change (∑ j ∈ range (n+2+1), a (n+2) j * χ ((↑(n+2) : ℤ)-2*j)) = _
    unfold S
    rw [sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,sub_zero,ha,one_mul,Nat.cast_add,Nat.cast_ofNat]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 2
    push_cast
    ring
  have hsmall : H n = S (a n) := by
    change (∑ j ∈ range (n+1), a n j * χ ((n : ℤ)-2*j)) = _
    unfold S
    rw [sum_range_succ (fun j : ℕ => a n j * χ ((n : ℤ)-2*j)) (n+1),hzero,zero_mul,add_zero]
  change (χ 1+χ (-1))*H (n+1) = H (n+2)+(1-(q : ℂ)^(n+1))*H n
  rw [add_mul,hplus,hminus,hbig,hsmall]
  unfold S
  have hfoldLeft : (∑ j ∈ range (n+2), a (n+1) (j+1)*χ ((n : ℤ)-2*j)) +
      (∑ j ∈ range (n+2), a (n+1) j*χ ((n : ℤ)-2*j)) =
      ∑ j ∈ range (n+2), (a (n+1) (j+1)+a (n+1) j)*χ ((n : ℤ)-2*j) := by
    simp_rw [add_mul,sum_add_distrib]
  rw [add_right_comm, hfoldLeft]
  simp_rw [hstep, add_mul, sum_add_distrib, mul_assoc (1-(q : ℂ)^(n+1)),← mul_sum]
  ac_rfl

#print axioms canonical_q_hermite_circle_zero
#print axioms canonical_q_hermite_circle_one
#print axioms canonical_q_hermite_circle_recurrence

end SixBirdsBH.Replica
