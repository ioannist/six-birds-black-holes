import SixBirdsBH.Limits.UniformPurity.Primary
import SixBirdsBH.Limits.UniformPurity.Geometric

/-! Pending focused receipt. Explicit scalar excess estimate for the DERIVED
source moment; no entropy/rank/Markov or probabilistic source is assumed here. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.UniformPurity

def profileMean (N K d : ℝ) : ℝ :=
  d⁻¹*(1+(d^2-1)*((K-1)/(N^2-1)))

theorem scalar_left_excess (N K d : ℝ) (hN:1<N) (hK:1≤K) (hKN:K≤N^2) (hd:0<d) :
    d*profileMean N K d-1≤K*d^2/N^2 := by
  have hN0 : N≠0 := by linarith
  have hd0 : d≠0 := ne_of_gt hd
  have hn : 0<N^2-1 := by nlinarith
  have hn0 : N^2-1≠0 := ne_of_gt hn
  have hid : K*d^2/N^2-(d*profileMean N K d-1)=
      (N^2*(K-1)+d^2*(N^2-K))/(N^2*(N^2-1)) := by
    unfold profileMean
    field_simp [hN0,hd0,hn0]
    ring
  have hnum : 0≤N^2*(K-1)+d^2*(N^2-K) :=
    add_nonneg (mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hK))
      (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hKN))
  have hden : 0<N^2*(N^2-1) := mul_pos (sq_pos_of_pos (by linarith)) hn
  have h := div_nonneg hnum (le_of_lt hden)
  rw [← hid] at h
  linarith

theorem scalar_right_excess (N K d : ℝ) (hN:1<N) (hK:1≤K) (hKN:K≤N^2) (hd:0<d) :
    (N^2/(K*d))*profileMean N K d-1≤N^2/(K*d^2) := by
  have hN0 : N≠0 := by linarith
  have hd0 : d≠0 := ne_of_gt hd
  have hKpos : 0<K := by linarith
  have hK0 : K≠0 := ne_of_gt hKpos
  have hn : 0<N^2-1 := by nlinarith
  have hn0 : N^2-1≠0 := ne_of_gt hn
  have hid : N^2/(K*d^2)-((N^2/(K*d))*profileMean N K d-1)=
      (N^2*(K-1)+d^2*(N^2-K))/(d^2*K*(N^2-1)) := by
    unfold profileMean
    field_simp [hN0,hd0,hK0,hn0]
    ring
  have hnum : 0≤N^2*(K-1)+d^2*(N^2-K) :=
    add_nonneg (mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hK))
      (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hKN))
  have hden : 0<d^2*K*(N^2-1) := mul_pos (mul_pos (sq_pos_of_pos hd) hKpos) hn
  have h := div_nonneg hnum (le_of_lt hden)
  rw [← hid] at h
  linarith

theorem two_power_quotient (a b : ℕ) (hab:a≤b) :
    (2 : ℝ)^a/(2 : ℝ)^b=(1/2 : ℝ)^(b-a) := by
  rw [one_div_pow]
  apply (div_eq_div_iff (pow_ne_zero b (by norm_num : (2 : ℝ)≠0))
    (pow_ne_zero (b-a) (by norm_num : (2 : ℝ)≠0))).2
  rw [one_mul,← pow_add,Nat.add_sub_of_le hab]

/-- All-size explicit mean-excess envelope, expressed with NATURAL distance
rather than an unsafe truncated h-q+s parameter or an unproved source row. -/
theorem source_mean_excess_envelope (N q t : ℕ) (hN:0<N) (hq:q≤N) (ht:t≤N) :
    (2 : ℝ)^(min t (N-t+q))*
      (((2 : ℝ)^t)⁻¹*(1+((4 : ℝ)^t-1)*
        (((2 : ℝ)^(N-q)-1)/((4 : ℝ)^N-1))))-1≤
      (1/2 : ℝ)^Nat.dist (2*t) (N+q) := by
  have hNdim : 1<(2 : ℝ)^N := one_lt_pow₀ (by norm_num) (by omega)
  have hK : 1≤(2 : ℝ)^(N-q) := one_le_pow₀ (by norm_num)
  have hKN : (2 : ℝ)^(N-q)≤((2 : ℝ)^N)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : 0<(2 : ℝ)^t := pow_pos (by norm_num) t
  simp only [← square_two_pow]
  change (2 : ℝ)^(min t (N-t+q))*profileMean ((2 : ℝ)^N) ((2 : ℝ)^(N-q)) ((2 : ℝ)^t)-1≤_
  by_cases hside:2*t≤N+q
  · have hm : min t (N-t+q)=t := min_eq_left (by omega)
    rw [hm]
    calc
      _≤(2 : ℝ)^(N-q)*((2 : ℝ)^t)^2/((2 : ℝ)^N)^2 :=
        scalar_left_excess _ _ _ hNdim hK hKN hd
      _=(1/2 : ℝ)^Nat.dist (2*t) (N+q) := by
        rw [← pow_mul,← pow_add,← pow_mul]
        have he : N-q+t*2≤N*2 := by omega
        rw [two_power_quotient _ _ he]
        congr 1
        rw [Nat.dist_eq_sub_of_le hside]
        omega
  · have hside' : N+q≤2*t := by omega
    have hm : min t (N-t+q)=N-t+q := min_eq_right (by omega)
    have hpower : (2 : ℝ)^(N-t+q)=
        ((2 : ℝ)^N)^2/((2 : ℝ)^(N-q)*(2 : ℝ)^t) := by
      apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ)≠0))
        (pow_ne_zero _ (by norm_num : (2 : ℝ)≠0)))).2
      simp only [← pow_add,← pow_mul]
      congr 1
      omega
    rw [hm,hpower]
    calc
      _≤((2 : ℝ)^N)^2/((2 : ℝ)^(N-q)*((2 : ℝ)^t)^2) :=
        scalar_right_excess _ _ _ hNdim hK hKN hd
      _=(1/2 : ℝ)^Nat.dist (2*t) (N+q) := by
        rw [← pow_mul,← pow_mul,← pow_add]
        have he : N*2≤N-q+t*2 := by omega
        rw [two_power_quotient _ _ he]
        congr 1
        rw [Nat.dist_eq_sub_of_le_right hside']
        omega

#print axioms scalar_left_excess
#print axioms scalar_right_excess
#print axioms two_power_quotient
#print axioms source_mean_excess_envelope
end SixBirdsBH.Limits.UniformPurity
