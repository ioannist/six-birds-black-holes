import SixBirdsBH.Replica.CanonicalHeatSource
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The real q-Gamma factors in the canonical edge kernel. The
positive product normalization is fixed before the regulator limit. -/
noncomputable section
open Finset Filter Set
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def qGammaFactor (lam x : ℝ) (n : ℕ) : ℝ :=
  1-Real.exp (-lam*((n : ℝ)+x))

def canonicalQBracket (lam x : ℝ) : ℝ :=
  qGammaFactor lam x 0 / (1-canonicalHeatQ lam)

def canonicalLogQGamma (lam x : ℝ) : ℝ :=
  (1-x)*Real.log (1-canonicalHeatQ lam) +
    (∑' n : ℕ, Real.log (qGammaFactor lam 1 n)) -
    (∑' n : ℕ, Real.log (qGammaFactor lam x n))

theorem q_gamma_factor_pos (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) (n : ℕ) :
    0 < qGammaFactor lam x n := by
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  have hn : 0 < (n : ℝ)+x := by positivity
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) hn

theorem q_gamma_factor_log_summable (lam x : ℝ) (hlam : 0 < lam) :
    Summable (fun n : ℕ => Real.log (qGammaFactor lam x n)) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he (n : ℕ) : Real.exp (-lam*((n : ℝ)+x)) = q^n*Real.exp (-lam*x) := by
    rw [mul_add,Real.exp_add,show -lam * (n : ℝ) = (n : ℝ)*(-lam) by ring,Real.exp_nat_mul]
    rfl
  simpa only [qGammaFactor,sub_eq_add_neg,he] using Real.summable_log_one_add_of_summable
    ((summable_geometric_of_lt_one hq₀.le hq₁).mul_right (Real.exp (-lam*x))).neg

theorem canonical_q_bracket_pos (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    0 < canonicalQBracket lam x := by
  have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (q_gamma_factor_pos lam x hlam hx 0) (sub_pos.mpr hq)

theorem canonical_log_q_gamma_one (lam : ℝ) : canonicalLogQGamma lam 1 = 0 := by
  simp [canonicalLogQGamma]

theorem canonical_log_q_gamma_recurrence (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    canonicalLogQGamma lam (x+1) = canonicalLogQGamma lam x + Real.log (canonicalQBracket lam x) := by
  have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h (n : ℕ) : qGammaFactor lam x (n+1) = qGammaFactor lam (x+1) n := by
    unfold qGammaFactor
    push_cast
    ring_nf
  have hs : (∑' n : ℕ, Real.log (qGammaFactor lam x n)) =
      Real.log (qGammaFactor lam x 0) + ∑' n : ℕ, Real.log (qGammaFactor lam (x+1) n) := by
    calc
      _ = Real.log (qGammaFactor lam x 0) + ∑' n : ℕ, Real.log (qGammaFactor lam x (n+1)) :=
        (q_gamma_factor_log_summable lam x hlam).tsum_eq_zero_add
      _ = _ := congrArg (Real.log (qGammaFactor lam x 0) + ·)
        (tsum_congr fun n => congrArg Real.log (h n))
  unfold canonicalLogQGamma canonicalQBracket
  rw [hs,Real.log_div (q_gamma_factor_pos lam x hlam hx 0).ne' (sub_pos.mpr hq).ne']
  ring

private theorem q_gamma_factor_concave (lam : ℝ) (n : ℕ) :
    ConcaveOn ℝ (Ioi 0) (fun x => qGammaFactor lam x n) := by
  refine ⟨convex_Ioi _,fun x hx y hy a b ha hb hab => ?_⟩
  have h := convexOn_exp.2 (mem_univ (-lam*((n : ℝ)+x)))
    (mem_univ (-lam*((n : ℝ)+y))) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a*(-lam*((n : ℝ)+x)) + b*(-lam*((n : ℝ)+y)) =
      -lam*((n : ℝ)+(a*x+b*y)) := by linear_combination (-lam*(n : ℝ))*hab
  rw [he] at h
  unfold qGammaFactor
  linarith

private theorem q_gamma_neg_log_convex (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun x => -Real.log (qGammaFactor lam x n)) := by
  refine ⟨convex_Ioi _,fun x hx y hy a b ha hb hab => ?_⟩
  have hx' := q_gamma_factor_pos lam x hlam hx n
  have hy' := q_gamma_factor_pos lam y hlam hy n
  have hz : a • qGammaFactor lam x n+b • qGammaFactor lam y n ∈ Ioi (0 : ℝ) :=
    (convex_Ioi (0 : ℝ)) hx' hy' ha hb hab
  have hl := Real.log_le_log hz ((q_gamma_factor_concave lam n).2 hx hy ha hb hab)
  have hh := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simpa only [smul_neg,neg_add] using neg_le_neg (hh.trans hl)

theorem canonical_log_q_gamma_convex (lam : ℝ) (hlam : 0 < lam) :
    ConvexOn ℝ (Ioi 0) (canonicalLogQGamma lam) := by
  refine ⟨convex_Ioi _,fun x hx y hy a b ha hb hab => ?_⟩
  let f (z : ℝ) (n : ℕ) := -Real.log (qGammaFactor lam z n)
  have hs (z : ℝ) : Summable (f z) := (q_gamma_factor_log_summable lam z hlam).neg
  have hsum : (∑' n, f (a*x+b*y) n) ≤ a*(∑' n, f x n)+b*(∑' n, f y n) := by
    rw [← tsum_mul_left,← tsum_mul_left,← (Summable.mul_left a (hs x)).tsum_add
      (Summable.mul_left b (hs y))]
    exact (hs _).tsum_le_tsum (fun n => (q_gamma_neg_log_convex lam hlam n).2 hx hy ha hb hab)
      ((hs x).mul_left a |>.add ((hs y).mul_left b))
  simp only [f,tsum_neg] at hsum
  simp only [smul_eq_mul,canonicalLogQGamma]
  linear_combination hsum - (Real.log (1-canonicalHeatQ lam) +
    (∑' n, Real.log (qGammaFactor lam 1 n)))*hab

/-- The deformed integer spacing converges to the ordinary real
spacing through the one-sided regulator limit. -/
theorem canonical_q_bracket_tendsto (x : ℝ) :
    Tendsto (fun lam => canonicalQBracket lam x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 1-Real.exp (-t*x)) x 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).neg).mul_const x).exp.const_sub 1)
  have ht (x : ℝ) : Tendsto (fun t : ℝ => t⁻¹*(1-Real.exp (-t*x))) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_add,neg_zero,zero_mul,Real.exp_zero,sub_self,sub_zero,smul_eq_mul] using
      (hd x).tendsto_slope_zero_right
  have h := (ht x).div (ht 1) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  change t⁻¹*(1-Real.exp (-t*x))/(t⁻¹*(1-Real.exp (-t*1))) = _
  rw [mul_one,mul_div_mul_left _ _ (inv_ne_zero (show t ≠ 0 from (show 0 < t from ht0).ne'))]
  simp [canonicalQBracket,qGammaFactor,canonicalHeatQ]

private theorem canonical_q_bracket_log_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun lam => Real.log (canonicalQBracket lam x)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log x)) :=
  (Real.continuousAt_log hx.ne').tendsto.comp (canonical_q_bracket_tendsto x)

private theorem canonical_log_q_gamma_add_nat (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) (n : ℕ) :
    canonicalLogQGamma lam (x+n) = canonicalLogQGamma lam x +
      ∑ m ∈ range n, Real.log (canonicalQBracket lam (x+m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,canonical_log_q_gamma_recurrence lam (x+n) hlam (by positivity),
      ih,Finset.sum_range_succ,add_assoc]

private def logQGammaLower (lam x : ℝ) (n : ℕ) : ℝ :=
  x*Real.log (canonicalQBracket lam n) +
    (∑ m ∈ range n, Real.log (canonicalQBracket lam (1+m))) -
      ∑ m ∈ range (n+1), Real.log (canonicalQBracket lam (x+m))

private def logQGammaUpper (lam x : ℝ) (n : ℕ) : ℝ :=
  logQGammaLower lam x n + x*(Real.log (canonicalQBracket lam (n+1)) -
    Real.log (canonicalQBracket lam n))

private theorem canonical_log_q_gamma_sandwich (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x)
    (hx₁ : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    logQGammaLower lam x n ≤ canonicalLogQGamma lam x ∧
      canonicalLogQGamma lam x ≤ logQGammaUpper lam x n := by
  let f := canonicalLogQGamma lam
  let B (y : ℝ) := Real.log (canonicalQBracket lam y)
  let N := (n : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfx : f (N+x) = f x + ∑ m ∈ range (n+1), B (x+m) := by
    simpa [f,N,B,add_left_comm,add_comm,add_assoc] using
      canonical_log_q_gamma_add_nat lam x hlam hx (n+1)
  have hfN : f N = ∑ m ∈ range n, B (1+m) := by
    simpa [f,N,B,add_comm,canonical_log_q_gamma_one] using
      canonical_log_q_gamma_add_nat lam 1 hlam one_pos n
  have hfstep (a : ℝ) (ha : 0 < a) : f (a+1) = f a+B a :=
    canonical_log_q_gamma_recurrence lam a hlam ha
  have hfconv : ConvexOn ℝ (Ioi 0) f := canonical_log_q_gamma_convex lam hlam
  have hlo := (convexOn_iff_slope_mono_adjacent.mp hfconv).2 hn'
    (show N+x ∈ Ioi (0 : ℝ) from (show 0 < N+x by positivity))
    (show (n : ℝ) < N by dsimp [N]; linarith)
    (show N < N+x by linarith)
  have hB : f N-f (n : ℝ) = B n := by
    change f ((n : ℝ)+1)-f n = B n
    rw [hfstep n hn',add_sub_cancel_left]
  rw [hB,show N-(n : ℝ)=1 by unfold N; ring,div_one,add_sub_cancel_left] at hlo
  have hl := (le_div_iff₀ hx).1 hlo
  have hup := hfconv.2 (show N ∈ Ioi (0 : ℝ) from hN)
    (show N+1 ∈ Ioi (0 : ℝ) from (show 0 < N+1 by positivity))
    (show 0 ≤ 1-x by linarith) hx.le (show 1-x+x=1 by ring)
  simp only [smul_eq_mul] at hup
  rw [show (1-x)*N+x*(N+1)=N+x by ring,hfstep N hN,hfx,hfN] at hup
  rw [hfx,hfN] at hl
  constructor
  · change x*B n + (∑ m ∈ range n, B (1+m)) - (∑ m ∈ range (n+1), B (x+m)) ≤ f x
    linarith
  · change f x ≤ x*B n + (∑ m ∈ range n, B (1+m)) - (∑ m ∈ range (n+1), B (x+m)) +
      x*(B N-B n)
    linarith

private theorem sum_log_successors (n : ℕ) :
    (∑ m ∈ range n, Real.log (1+(m : ℝ))) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),Nat.cast_succ,add_comm]
    rw [add_comm (n : ℝ) 1]

private theorem log_q_gamma_lower_tendsto (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun lam => logQGammaLower lam x n) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.BohrMollerup.logGammaSeq x n)) := by
  have h₀ := (canonical_q_bracket_log_tendsto n (by exact_mod_cast hn)).const_mul x
  have h₁ := tendsto_finset_sum (range n) (fun m _ =>
    canonical_q_bracket_log_tendsto (1+(m : ℝ)) (by positivity))
  have h₂ := tendsto_finset_sum (range (n+1)) (fun m _ =>
    canonical_q_bracket_log_tendsto (x+(m : ℝ)) (by positivity))
  simpa only [logQGammaLower,Real.BohrMollerup.logGammaSeq,sum_log_successors] using (h₀.add h₁).sub h₂

private theorem log_q_gamma_upper_tendsto (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun lam => logQGammaUpper lam x n) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.BohrMollerup.logGammaSeq x n+x*(Real.log (n+1)-Real.log n))) := by
  have h₀ := canonical_q_bracket_log_tendsto (n+1) (by positivity)
  have h₁ := canonical_q_bracket_log_tendsto n (by exact_mod_cast hn)
  exact (log_q_gamma_lower_tendsto x hx n hn).add ((h₀.sub h₁).const_mul x)

/-- Local positive-real q-Gamma convergence on the fundamental
interval. The proof fixes the truncation before removing the regulator
and then squeezes using the ordinary Euler-Gamma sequence. -/
theorem canonical_log_q_gamma_tendsto (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) :
    Tendsto (fun lam => canonicalLogQGamma lam x) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (Real.Gamma x))) := by
  let L := Real.log (Real.Gamma x)
  have hL : Tendsto (Real.BohrMollerup.logGammaSeq x) atTop (𝓝 L) :=
    Real.BohrMollerup.tendsto_log_gamma hx
  have hU : Tendsto (fun n : ℕ => Real.BohrMollerup.logGammaSeq x n +
      x*(Real.log (n+1)-Real.log n)) atTop (𝓝 L) := by
    simpa using hL.add (Real.tendsto_log_nat_add_one_sub_log.const_mul x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlowN : ∀ᶠ n in atTop, L-ε < Real.BohrMollerup.logGammaSeq x n :=
    hL (lt_mem_nhds (show L-ε < L by linarith))
  have huppN : ∀ᶠ n : ℕ in atTop,
      Real.BohrMollerup.logGammaSeq x n+x*(Real.log (n+1)-Real.log n) < L+ε :=
    hU (gt_mem_nhds (show L < L+ε by linarith))
  obtain ⟨n,hn,hl,hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hlowN.and huppN)).exists
  have hlow : ∀ᶠ lam in 𝓝[>] (0 : ℝ), L-ε < logQGammaLower lam x n :=
    (log_q_gamma_lower_tendsto x hx n hn) (lt_mem_nhds hl)
  have hupp : ∀ᶠ lam in 𝓝[>] (0 : ℝ), logQGammaUpper lam x n < L+ε :=
    (log_q_gamma_upper_tendsto x hx n hn) (gt_mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin,hlow,hupp] with lam hlam h₀ h₁
  have h := canonical_log_q_gamma_sandwich lam x hlam hx hx₁ n hn
  rw [Real.dist_eq,abs_lt]
  change -ε < canonicalLogQGamma lam x-L ∧ canonicalLogQGamma lam x-L < ε
  constructor <;> linarith [h.1,h.2]

#print axioms canonical_q_bracket_pos
#print axioms canonical_log_q_gamma_one
#print axioms canonical_log_q_gamma_recurrence
#print axioms canonical_log_q_gamma_convex
#print axioms canonical_q_bracket_tendsto
#print axioms canonical_log_q_gamma_tendsto

end SixBirdsBH.Replica
