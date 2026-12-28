import SixBirdsBH.Limits.RecoveryFailure.Counts

/-! UNCHECKED. Constant-one finite-cut dyadic envelopes. Every natural
subtraction is protected by the stated comparison; no negative exponent is
silently truncated. No source applicability is asserted in this leaf. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime

/-- Exact dimension ratio bound, including accessible size0 but excluding
physical size0 where there is no normalized noncentral carrier. -/
theorem support_ratio_le (N a : ℕ) (hN:0<N) (ha:a≤N) :
    (((4^a-1 : ℕ) : ℝ)/((4^N-1 : ℕ) : ℝ))≤(2 : ℝ)^(2*a)/(2 : ℝ)^(2*N) := by
  have h1a : 1≤(4 : ℕ)^a := Nat.one_le_pow a 4 (by decide)
  have h1N : 1≤(4 : ℕ)^N := Nat.one_le_pow N 4 (by decide)
  have hpN : 1<(4 : ℝ)^N := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hN)
  have hpow : (4 : ℝ)^a≤(4 : ℝ)^N := pow_le_pow_right₀ (by norm_num) ha
  have hr : (((4^a-1 : ℕ) : ℝ)/((4^N-1 : ℕ) : ℝ))≤(4 : ℝ)^a/(4 : ℝ)^N := by
    rw [Nat.cast_sub h1a,Nat.cast_sub h1N,Nat.cast_pow,Nat.cast_pow]
    norm_num only [Nat.cast_ofNat,Nat.cast_one]
    apply (div_le_div_iff₀ (by linarith) (by positivity)).2
    nlinarith
  simpa only [show (4 : ℝ)=2^2 by norm_num,←pow_mul] using hr

theorem early_dyadic_envelope (N m k s a : ℕ) (hN:0<N)
    (hsize:N=m+k+s) (ha:a≤N) (hearly:2*a≤N+m+k) :
    ((2^s : ℕ) : ℝ)*(((4^a-1 : ℕ) : ℝ)/((4^N-1 : ℕ) : ℝ))≤
      (1/2 : ℝ)^(N+m+k-2*a) := by
  have hrat := support_ratio_le N a hN ha
  have hle := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ)≤(2^s : ℕ) by positivity)
  have hpow : (2 : ℝ)^s*(2 : ℝ)^(2*a)*(2 : ℝ)^(N+m+k-2*a)=(2 : ℝ)^(2*N) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have he : ((2^s : ℕ) : ℝ)*((2 : ℝ)^(2*a)/(2 : ℝ)^(2*N))=
      (1/2 : ℝ)^(N+m+k-2*a) := by
    rw [Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [div_pow,one_pow]
    apply (eq_div_iff (by positivity : (2 : ℝ)^(N+m+k-2*a)≠0)).2
    rw [←mul_div_assoc,div_mul_eq_mul_div,hpow,div_self (by positivity)]
  exact hle.trans_eq he

/-- Both actual bad-input counts are bounded by the same exact power of2. -/
theorem bad_counts_le_power (N m k : ℕ) (hm:m≤N) :
    (((4^m-1)*2^(N-m+k) : ℕ) : ℝ)≤(2 : ℝ)^(N+m+k) ∧
    (((2^m-1)*2^(N+k) : ℕ) : ℝ)≤(2 : ℝ)^(N+m+k) := by
  constructor
  · have h : ((4^m-1)*2^(N-m+k) : ℕ)≤4^m*2^(N-m+k) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have he : (4 : ℕ)^m*2^(N-m+k)=2^(N+m+k) := by
      rw [show (4 : ℕ)=2^2 by decide,←pow_mul,←pow_add]
      congr 1
      omega
    rw [he] at h
    exact_mod_cast h
  · have h : ((2^m-1)*2^(N+k) : ℕ)≤2^m*2^(N+k) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have he : (2 : ℕ)^m*2^(N+k)=2^(N+m+k) := by
      rw [←pow_add]
      congr 1
      omega
    rw [he] at h
    exact_mod_cast h

theorem late_dyadic_envelope (N B a : ℕ) (hN:0<N) (ha:a≤N) (hlate:B≤2*a) :
    (2 : ℝ)^B*(((4^(N-a)-1 : ℕ) : ℝ)/((4^N-1 : ℕ) : ℝ))≤
      (1/2 : ℝ)^(2*a-B) := by
  have hrat := support_ratio_le N (N-a) hN (Nat.sub_le _ _)
  have hle := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ)≤(2 : ℝ)^B by positivity)
  have hpow : (2 : ℝ)^B*(2 : ℝ)^(2*(N-a))*(2 : ℝ)^(2*a-B)=(2 : ℝ)^(2*N) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have he : (2 : ℝ)^B*((2 : ℝ)^(2*(N-a))/(2 : ℝ)^(2*N))=
      (1/2 : ℝ)^(2*a-B) := by
    rw [div_pow,one_pow]
    apply (eq_div_iff (by positivity : (2 : ℝ)^(2*a-B)≠0)).2
    rw [←mul_div_assoc,div_mul_eq_mul_div,hpow,div_self (by positivity)]
  exact hle.trans_eq he

#print axioms support_ratio_le
#print axioms early_dyadic_envelope
#print axioms bad_counts_le_power
#print axioms late_dyadic_envelope
end SixBirdsBH.Limits.RecoveryTime
