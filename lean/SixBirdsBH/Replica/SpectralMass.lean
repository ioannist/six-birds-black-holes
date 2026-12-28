import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Trace-weighted spectral tests for the two-atom replica limit.
Coefficients are the actual eigenvalues, so exact zero eigenvalues carry
no trace weight. -/
noncomputable section
open Finset
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

variable {I : Type*} [Fintype I]

def spectralTraceTest (p : I → ℝ) (f : ℝ → ℝ) : ℝ := ∑ i, p i * f (p i)

def spectralPowerSum (p : I → ℝ) (n : ℕ) : ℝ := ∑ i, (p i)^n

def spectralTargetTest (r : ℝ) (f : ℝ → ℝ) : ℝ := r * f r + (1-r) * f 0

private theorem spectral_test_interpolation (r x : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |f a-f b| ≤ |a-b|) :
    let m := (f r-f 0)/r
    |m| ≤ 1 ∧ |f x-(f 0+m*x)| ≤ 2*x ∧ |f x-(f 0+m*x)| ≤ 2*|x-r| := by
  intro m
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.le, hr₁⟩
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, hx₁⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : |m| ≤ 1 := by
    change |(f r-f 0)/r| ≤ 1
    rw [abs_div, abs_of_nonneg hr.le, div_le_iff₀ hr, one_mul]
    simpa [abs_of_nonneg hr.le] using hf r 0 hr' hzero
  have he : f 0 + m*r = f r := by
    dsimp [m]
    rw [div_mul_cancel₀ _ hr.ne']
    ring
  have hleft := hf x 0 hx' hzero
  have hright := hf x r hx' hr'
  refine ⟨hm, ?_, ?_⟩
  · rw [show f x-(f 0+m*x) = (f x-f 0) + -(m*x) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hx]
    simp only [sub_zero, abs_of_nonneg hx] at hleft
    linarith [mul_le_of_le_one_left hx hm]
  · rw [show f x-(f 0+m*x) = (f x-f r) + -(m*(x-r)) by rw [← he]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg, abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg (x-r)) hm]

/-- A finite quantitative return to the two trace-mass atoms using the
nonnegative polynomial `x(x-r)^2`. This uses a linear interpolant for
the spectral test and retains the actual trace weights. -/
theorem spectral_trace_mass_two_atom_bound (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∑ i, p i = 1)
    (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ)
    (hf : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |f a-f b| ≤ |a-b|) :
    |spectralTraceTest p f-spectralTargetTest r f| ≤ 2*ε +
      (2/ε^3)*(|spectralPowerSum p 4 - r^4| + 2*r*|spectralPowerSum p 3 - r^3| +
        r^2*|spectralPowerSum p 2 - r^2|) + |spectralPowerSum p 2 - r^2| := by
  let m := (f r-f 0)/r
  let Q (x : ℝ) := x*(x-r)^2
  have hm : |m| ≤ 1 := (spectral_test_interpolation r 0 hr hr₁ le_rfl zero_le_one f hf).1
  have he : f 0+m*r = f r := by
    dsimp [m]; rw [div_mul_cancel₀ _ hr.ne']; ring
  have hb (i : I) : |f (p i)-(f 0+m*p i)| ≤ 2*ε + (2/ε^3)*Q (p i) := by
    obtain ⟨_, hzero, hone⟩ := spectral_test_interpolation r (p i) hr hr₁ (hp i).1 (hp i).2 f hf
    have hq : 0 ≤ Q (p i) := mul_nonneg (hp i).1 (sq_nonneg _)
    by_cases h : p i ≤ ε ∨ |p i-r| ≤ ε
    · have hsmall : |f (p i)-(f 0+m*p i)| ≤ 2*ε := by
        rcases h with h | h <;> linarith
      exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · push_neg at h
      have hq' : ε^3 ≤ Q (p i) := by
        have hs : ε^2 ≤ (p i-r)^2 := by
          rw [← sq_abs (p i-r)]
          exact pow_le_pow_left₀ hε.le h.2.le 2
        exact (by rw [pow_succ' ε 2]; exact mul_le_mul h.1.le hs (sq_nonneg _) (hp i).1)
      have hlarge : 2 ≤ (2/ε^3)*Q (p i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      exact hzero.trans (by linarith [(hp i).2])
  have hqsum : spectralTraceTest p Q = spectralPowerSum p 4 - 2*r*spectralPowerSum p 3 +
      r^2*spectralPowerSum p 2 := by
    unfold spectralTraceTest spectralPowerSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; dsimp [Q]; ring
  have hqbound : spectralTraceTest p Q ≤ |spectralPowerSum p 4-r^4| +
      2*r*|spectralPowerSum p 3-r^3| + r^2*|spectralPowerSum p 2-r^2| := by
    rw [hqsum]
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (spectralPowerSum p 2-r^2)) (sq_nonneg r)
    have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs (spectralPowerSum p 3-r^3)) (by positivity : 0 ≤ 2*r)
    linarith [le_abs_self (spectralPowerSum p 4-r^4)]
  have hsum : |∑ i, p i * (f (p i)-(f 0+m*p i))| ≤ 2*ε + (2/ε^3)*spectralTraceTest p Q := by
    have hterm (i : I) : |p i * (f (p i)-(f 0+m*p i))| ≤ p i * (2*ε+(2/ε^3)*Q (p i)) := by
      rw [abs_mul, abs_of_nonneg (hp i).1]
      exact mul_le_mul_of_nonneg_left (hb i) (hp i).1
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hterm i))).trans_eq ?_
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htrace, one_mul]
    unfold spectralTraceTest
    rw [Finset.mul_sum]
    apply congrArg (fun y : ℝ => 2*ε + y)
    apply Finset.sum_congr rfl
    intro i _; ring
  have hE : spectralTraceTest p f-spectralTargetTest r f =
      (∑ i, p i * (f (p i)-(f 0+m*p i))) + m*(spectralPowerSum p 2-r^2) := by
    unfold spectralTraceTest spectralTargetTest spectralPowerSum
    conv_lhs => rw [← he]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hzero : (∑ i, p i*f 0) = f 0 := by rw [← Finset.sum_mul, htrace, one_mul]
    have hm₂ : (∑ i, p i*(m*p i)) = m*∑ i, (p i)^2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hzero, hm₂]
    ring
  rw [hE]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · have hcoef : 0 ≤ (2 : ℝ)/ε^3 := by positivity
    exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqbound hcoef))
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hm

#print axioms spectral_trace_mass_two_atom_bound

def spectralSmallMass (p : I → ℝ) (η : ℝ) : ℝ := ∑ i, if p i ≤ η then p i else 0

def spectralOrdinaryEntropy (p : I → ℝ) : ℝ := ∑ i, -(p i * Real.log (p i))

def spectralReplicaError (p : I → ℝ) (r : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (K.choose k : ℝ)*|spectralPowerSum p (k+1)-r^(k+1)|

/-- The zeroth moment of the trace-weighted measure is its exact total
mass. Only the positive test powers require a replica error. -/
def spectralPositiveReplicaError (p : I → ℝ) (r : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1),
    if k=0 then 0 else (K.choose k : ℝ)*|spectralPowerSum p (k+1)-r^(k+1)|

private theorem spectral_positive_replica_error_le (p : I → ℝ) (r : ℝ) (K : ℕ) :
    spectralPositiveReplicaError p r K ≤ spectralReplicaError p r K := by
  unfold spectralPositiveReplicaError spectralReplicaError
  apply Finset.sum_le_sum
  intro k _
  split
  · positivity
  · exact le_rfl

private theorem spectral_binomial (K : ℕ) (x : ℝ) :
    (1-x)^K = ∑ k ∈ Finset.range (K+1), ((-1 : ℝ)^k*(K.choose k : ℝ))*x^k := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  simp only [one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_pow x]
  ring

private theorem spectral_binomial_trace (p : I → ℝ) (K : ℕ) :
    spectralTraceTest p (fun x => (1-x)^K) =
      ∑ k ∈ Finset.range (K+1), ((-1 : ℝ)^k*(K.choose k : ℝ))*spectralPowerSum p (k+1) := by
  unfold spectralTraceTest spectralPowerSum
  simp_rw [spectral_binomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _; rw [pow_succ]; ring

/-- Pathwise lower tail on actual trace mass, including all moment
errors up to the chosen replica cutoff. -/
theorem spectral_small_mass_replica_bound_positive_orders (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∑ i, p i = 1)
    (r η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    1-r+r*(1-r)^K-(1-η)^K-spectralPositiveReplicaError p r K ≤ spectralSmallMass p η := by
  let M := spectralTraceTest p (fun x => (1-x)^K)
  let E := spectralPositiveReplicaError p r K
  have hM : M ≤ spectralSmallMass p η + (1-η)^K := by
    have hterm (i : I) : p i*(1-p i)^K ≤ (if p i ≤ η then p i else 0) + p i*(1-η)^K := by
      have h₀ : 0 ≤ (1-η)^K := pow_nonneg (sub_nonneg.mpr hη.2) _
      have hp₀ : 0 ≤ p i := (hp i).1
      have hq₀ : 0 ≤ 1-p i := sub_nonneg.mpr (hp i).2
      by_cases h : p i ≤ η
      · rw [if_pos h]
        have htest := pow_le_pow_left₀ hq₀ (by linarith : 1-p i ≤ 1) K
        rw [one_pow] at htest
        exact (mul_le_of_le_one_right hp₀ htest).trans (le_add_of_nonneg_right (mul_nonneg hp₀ h₀))
      · rw [if_neg h, zero_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ (by linarith [lt_of_not_ge h]) K) hp₀
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htrace, one_mul]
    rfl
  have hE : |M - (1-r+r*(1-r)^K)| ≤ E := by
    let c (k : ℕ) : ℝ := (-1 : ℝ)^k * (K.choose k : ℝ)
    have ht : r*(1-r)^K = ∑ k ∈ Finset.range (K+1), c k * r^(k+1) := by
      rw [spectral_binomial K r, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; dsimp [c]; rw [pow_succ]; ring
    have he : (∑ k ∈ Finset.range (K+1), c k * (if k=0 then 1-r else 0)) = 1-r := by
      rw [Finset.sum_eq_single 0]
      · simp [c]
      · intro k _ hk; simp [hk]
      · simp
    have hR : 1-r+r*(1-r)^K = ∑ k ∈ Finset.range (K+1), c k * (r^(k+1)+(if k=0 then 1-r else 0)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← ht, he, add_comm]
    have hdiff : M - (1-r+r*(1-r)^K) =
        ∑ k ∈ Finset.range (K+1), c k * (spectralPowerSum p (k+1) - (r^(k+1)+(if k=0 then 1-r else 0))) := by
      change spectralTraceTest p (fun x => (1-x)^K) - _ = _
      rw [hR, spectral_binomial_trace, ← Finset.sum_sub_distrib]
      simp_rw [mul_sub]
      rfl
    rw [hdiff]
    unfold E spectralPositiveReplicaError
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    have hc : |c k| = K.choose k := by simp [c, abs_mul, abs_pow]
    rw [abs_mul, hc]
    by_cases h : k=0
    · subst k
      simp only [zero_add, if_pos, pow_one, add_sub_cancel, spectralPowerSum, htrace, sub_self, abs_zero,
        mul_zero]
      exact le_rfl
    · simp [h]
  have hlow : -(M - (1-r+r*(1-r)^K)) ≤ E := (neg_le_abs _).trans hE
  linarith

theorem spectral_small_mass_replica_bound (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∑ i, p i = 1)
    (r η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    1-r+r*(1-r)^K-(1-η)^K-spectralReplicaError p r K ≤ spectralSmallMass p η :=
  (sub_le_sub_left (spectral_positive_replica_error_le p r K) _).trans
    (spectral_small_mass_replica_bound_positive_orders p hp htrace r η hη K)

/-- The ordinary entropy charges every positive eigenvalue in the small
trace-mass interval at least its common logarithmic scale. -/
theorem spectral_entropy_replica_lower_positive_orders (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∑ i, p i = 1)
    (r η : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hη : 0 < η) (hη₁ : η ≤ 1) (K : ℕ) :
    Real.log (1/η) * (1-r-(1-η)^K-spectralPositiveReplicaError p r K) ≤ spectralOrdinaryEntropy p := by
  have hlow := spectral_small_mass_replica_bound_positive_orders p hp htrace r η ⟨hη.le, hη₁⟩ K
  have hscale : 0 ≤ Real.log (1/η) := Real.log_nonneg ((one_le_div hη).2 hη₁)
  have hsum : Real.log (1/η) * spectralSmallMass p η ≤ spectralOrdinaryEntropy p := by
    unfold spectralSmallMass spectralOrdinaryEntropy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : p i ≤ η
    · rw [if_pos h]
      by_cases hz : p i = 0
      · simp [hz]
      · have hpos := lt_of_le_of_ne (hp i).1 (Ne.symm hz)
        rw [one_div, Real.log_inv, mul_comm, ← neg_mul_eq_mul_neg]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hpos h) (hp i).1)
    · rw [if_neg h, mul_zero, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (hp i).1 (Real.log_nonpos (hp i).1 (hp i).2)
  have hr₀ : 0 ≤ r * (1-r)^K := mul_nonneg hr.1 (pow_nonneg (sub_nonneg.mpr hr.2) _)
  have ht : 1-r-(1-η)^K-spectralPositiveReplicaError p r K ≤ spectralSmallMass p η := by linarith
  exact (mul_le_mul_of_nonneg_left ht hscale).trans hsum

theorem spectral_entropy_replica_lower (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∑ i, p i = 1)
    (r η : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hη : 0 < η) (hη₁ : η ≤ 1) (K : ℕ) :
    Real.log (1/η) * (1-r-(1-η)^K-spectralReplicaError p r K) ≤ spectralOrdinaryEntropy p :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left (spectral_positive_replica_error_le p r K) _)
    (Real.log_nonneg ((one_le_div hη).2 hη₁))).trans
    (spectral_entropy_replica_lower_positive_orders p hp htrace r η hr hη hη₁ K)

#print axioms spectral_small_mass_replica_bound
#print axioms spectral_entropy_replica_lower
#print axioms spectral_small_mass_replica_bound_positive_orders
#print axioms spectral_entropy_replica_lower_positive_orders

/-- Four physical moments, including the trace, suffice to identify
the limiting trace-mass pair against every bounded 1-Lipschitz test. -/
theorem spectral_two_atom_test_limit {d : ℕ → ℕ} (p : (n : ℕ) → Fin (d n) → ℝ)
    (hp : ∀ n i, p n i ∈ Set.Icc (0 : ℝ) 1) (htrace : ∀ n, ∑ i, p n i = 1)
    (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (h₂ : Filter.Tendsto (fun n => spectralPowerSum (p n) 2) Filter.atTop (𝓝 (r^2)))
    (h₃ : Filter.Tendsto (fun n => spectralPowerSum (p n) 3) Filter.atTop (𝓝 (r^3)))
    (h₄ : Filter.Tendsto (fun n => spectralPowerSum (p n) 4) Filter.atTop (𝓝 (r^4)))
    (f : ℝ → ℝ)
    (hf : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |f a-f b| ≤ |a-b|) :
    Filter.Tendsto (fun n => spectralTraceTest (p n) f) Filter.atTop (𝓝 (spectralTargetTest r f)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let E (k n : ℕ) := |spectralPowerSum (p n) k-r^k|
  have centered (k : ℕ)
      (h : Filter.Tendsto (fun n => spectralPowerSum (p n) k) Filter.atTop (𝓝 (r^k))) :
      Filter.Tendsto (E k) Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun n => spectralPowerSum (p n) k-r^k) Filter.atTop (𝓝 (r^k-r^k)) :=
      h.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa only [E, abs_zero] using hsub.abs
  have h₂' := centered 2 h₂
  have h₃' := centered 3 h₃
  have h₄' := centered 4 h₄
  have hlim : Filter.Tendsto (fun n => (2/ε^3)*(E 4 n + 2*r*E 3 n + r^2*E 2 n) + E 2 n)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((h₄'.add (h₃'.const_mul (2*r))).add (h₂'.const_mul (r^2))).const_mul (2/ε^3) |>.add h₂'
  filter_upwards [hlim.eventually_lt_const (by linarith : (0 : ℝ) < δ/2)] with n hn
  rw [dist_eq_norm, Real.norm_eq_abs]
  have h := spectral_trace_mass_two_atom_bound (p n) (hp n) (htrace n) r hr hr₁ ε hε f hf
  change |spectralTraceTest (p n) f-spectralTargetTest r f| ≤ 2*ε +
    (2/ε^3)*(E 4 n + 2*r*E 3 n + r^2*E 2 n) + E 2 n at h
  dsimp only [ε] at h hn
  linarith

#print axioms spectral_two_atom_test_limit

def spectralReplicaHead (N : ℕ) (C : ℝ) : ℕ := ⌊Real.sqrt (Real.log (N : ℝ)/(16*C))⌋₊

/-- The accepted growing cutoff pays the Gaussian replica factor at its
largest used copy number. The same cutoff sets the spectral threshold. -/
theorem spectral_replica_head_cost (N : ℕ) (C : ℝ) (hN : 1 ≤ N) (hC : 0 < C)
    (hK : 3 ≤ spectralReplicaHead N C) :
    let K := spectralReplicaHead N C
    let η := Real.log (K : ℝ) / (K : ℝ)
    0 < η ∧ η < 1 ∧ C*((K : ℝ)+1)^2 ≤ Real.log (N : ℝ)/4 ∧
      (1-η)^K ≤ 1/(K : ℝ) := by
  intro K η
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) < K := by linarith
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos hK1
  have hη : 0 < η := div_pos hlogK hK0
  have hη₁ : η < 1 := (div_lt_iff₀ hK0).2 (by linarith [Real.log_le_sub_one_of_pos hK0])
  have hn : 0 ≤ Real.log (N : ℝ)/(16*C) := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hN)) (by positivity)
  have hcap : (K : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)/(16*C)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hexp : C*((K : ℝ)+1)^2 ≤ Real.log (N : ℝ)/4 := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (K : ℝ)+1)
      (by linarith : (K : ℝ)+1 ≤ 2*Real.sqrt (Real.log (N : ℝ)/(16*C))) 2
    rw [mul_pow, Real.sq_sqrt hn] at hsq
    convert mul_le_mul_of_nonneg_left hsq hC.le using 1
    field_simp [hC.ne']
    ring
  refine ⟨hη, hη₁, hexp, ?_⟩
  have hle : 1-η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hη₁.le) hle K
  rw [← Real.exp_nat_mul] at hpow
  have harg : (K : ℝ)*(-η) = -Real.log (K : ℝ) := by
    dsimp [η]
    field_simp [hK0.ne']
  simpa only [harg, Real.exp_neg, Real.exp_log hK0, one_div] using hpow

#print axioms spectral_replica_head_cost

end SixBirdsBH.Replica
