import SixBirdsBH.Limits.OptimizedBudget.PairEntropy
import SixBirdsBH.Limits.OptimizedBudget.MeanRate

/-! Logarithmic rate of the ACTUAL finite pair-ball first-moment expression.
The orbit normalizer retains its exact Nat half; its integrality is proved
before casting or logging. No volume, mean-rate or probability premise is
supplied. PairBall is the full upper carrier, not just anticommuting outputs. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

def pairVolumeMean (N t z b : ℕ) : ℝ :=
  ((2^(2*z) : ℕ) : ℝ)*(PairBall.volume N t b : ℝ) /
    (((4^N-1)*(4^N/2) : ℕ) : ℝ)

def pairProfileExponent (tau kappa beta : ℝ) : ℝ :=
  (4*tau-2-2*kappa)*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau))

/-- Exact integrality: the cast of the actual finite half is the real half. -/
theorem pair_half_cast (N : ℕ) (hN : 0<N) :
    ((4^N/2 : ℕ) : ℝ)=(4 : ℝ)^N/2 := by
  have hdiv : 2∣(4 : ℕ)^N :=
    dvd_trans (show 2∣(4 : ℕ)^1 by decide) (pow_dvd_pow 4 (by omega : 1≤N))
  have h := Nat.div_mul_cancel hdiv
  have he : ((4^N/2 : ℕ) : ℝ)*2=(4 : ℝ)^N := by exact_mod_cast h
  linarith

private theorem pair_nonzero_normalizer (N : ℕ) (hN : 0<N) :
    0<((4^N-1 : ℕ) : ℝ) ∧ 0<((4^N/2 : ℕ) : ℝ) := by
  have hn : 4≤(4 : ℕ)^N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℕ)≤4) (show 1≤N by omega)
  constructor
  · exact_mod_cast (show 0<4^N-1 by omega)
  · rw [pair_half_cast N hN]
    positivity

theorem pairVolumeMean_pos (N t z b : ℕ) (hN : 0<N) : 0<pairVolumeMean N t z b := by
  have hd := pair_nonzero_normalizer N hN
  have hv : (0 : ℝ)<(PairBall.volume N t b : ℝ) := by exact_mod_cast pair_volume_pos N t b
  unfold pairVolumeMean
  rw [Nat.cast_mul]
  exact div_pos (mul_pos (by positivity) hv) (mul_pos hd.1 hd.2)

theorem pairVolumeMean_log_identity (N t z b : ℕ) (hN : 0<N) :
    Real.log (pairVolumeMean N t z b) =
      2*(z : ℝ)*Real.log 2+Real.log (PairBall.volume N t b : ℝ)-
        Real.log ((4^N-1 : ℕ) : ℝ)-Real.log ((4^N/2 : ℕ) : ℝ) := by
  have hd := pair_nonzero_normalizer N hN
  have hv : (0 : ℝ)<(PairBall.volume N t b : ℝ) := by exact_mod_cast pair_volume_pos N t b
  have hn : (0 : ℝ)<((2^(2*z) : ℕ) : ℝ) := by positivity
  have hnum : Real.log (((2^(2*z) : ℕ) : ℝ)*(PairBall.volume N t b : ℝ)) =
      2*(z : ℝ)*Real.log 2+Real.log (PairBall.volume N t b : ℝ) := by
    rw [Real.log_mul (ne_of_gt hn) (ne_of_gt hv),Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_pow]
    push_cast
    ring
  have hden : Real.log (((4^N-1)*(4^N/2) : ℕ) : ℝ) =
      Real.log ((4^N-1 : ℕ) : ℝ)+Real.log ((4^N/2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (ne_of_gt hd.1) (ne_of_gt hd.2)]
  unfold pairVolumeMean
  rw [Real.log_div (mul_ne_zero (ne_of_gt hn) (ne_of_gt hv))
    (by rw [Nat.cast_mul]; exact mul_ne_zero (ne_of_gt hd.1) (ne_of_gt hd.2)),hnum,hden]
  ring

theorem pair_half_log_rate (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (hp : ∀j,0<N j) :
    Tendsto (fun j=>Real.log ((4^(N j)/2 : ℕ) : ℝ)/(N j : ℝ))
      atTop (𝓝 (Real.log 4)) := by
  have hn : Tendsto (fun j=>(N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have he : Tendsto (fun j=>Real.log 2/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (Real.log 2)
  have hm := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>Real.log 4) atTop (𝓝 (Real.log 4))).sub he
  simp only [sub_zero] at hm
  apply hm.congr
  intro j
  rw [pair_half_cast (N j) (hp j),Real.log_div (by positivity) (by norm_num),Real.log_pow]
  have hz : (N j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (hp j)
  field_simp
  <;> ring

/-- The pair-ball mean exponent is earned from the actual Nat expression,
the finite entropy estimate, and normalized regime assumptions only. -/
theorem pairVolumeMean_log_rate (N t z b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto N atTop atTop) (hp : ∀j,0<N j)
    (hle : ∀j,t j≤N j) (htau : tau<1)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<15/16) :
    Tendsto (fun j=>Real.log (pairVolumeMean (N j) (t j) (z j) (b j))/(N j : ℝ))
      atTop (𝓝 (pairProfileExponent tau kappa beta)) := by
  have hv := pair_volume_rate N t b hN hle tau beta htau ht hb hbeta hbetaTop
  have hd := nonzero_label_log_rate N hN hp
  have hh := pair_half_log_rate N hN hp
  have hm := ((((hz.const_mul 2).mul_const (Real.log 2)).add hv).sub hd).sub hh
  have hlim : 2*(1-kappa)*Real.log 2+
      (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))-
        Real.log 4-Real.log 4 = pairProfileExponent tau kappa beta := by
    unfold pairProfileExponent
    rw [log_four_eq_two_log_two]
    ring
  rw [hlim] at hm
  apply hm.congr
  intro j
  rw [pairVolumeMean_log_identity _ _ _ _ (hp j)]
  ring

/-- The q16 peak is computed from the actual natural-log entropy formula. -/
theorem qary_sixteen_peak : Real.qaryEntropy 16 (15/16)=Real.log 16 := by
  have hd : Real.log ((16 : ℝ)/15)=Real.log 16-Real.log 15 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num [Real.qaryEntropy,Real.binEntropy]
  rw [hd]
  ring

theorem pair_exponent_cap (tau kappa : ℝ) (htau : tau<1) :
    pairProfileExponent tau kappa (15*(1-tau)/16)=2*(1-kappa)*Real.log 2 := by
  have ha : 1-tau≠0 := ne_of_gt (sub_pos.mpr htau)
  have hr : (15*(1-tau)/16)/(1-tau)=(15/16 : ℝ) := by
    field_simp
    <;> ring
  rw [pairProfileExponent,hr,qary_sixteen_peak,log_sixteen_eq_four_log_two]
  ring

/-- At kappa=1 EVERY strictly sub-peak nonnegative budget has a negative
pair exponent; equality at the peak is not incorrectly made strict. -/
theorem pair_exponent_one_negative (tau beta : ℝ) (htau : tau<1)
    (hb0 : 0≤beta) (hb : beta<15*(1-tau)/16) :
    pairProfileExponent tau 1 beta<0 := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hp : beta/(1-tau)<(15/16 : ℝ) := by
    apply (div_lt_iff₀ ha).mpr
    nlinarith
  have hmem : beta/(1-tau)∈Set.Icc (0 : ℝ) (1-1/16) := by
    refine ⟨div_nonneg hb0 ha.le,?_⟩
    convert hp.le using 1 <;> norm_num
  have hpeak : (15/16 : ℝ)∈Set.Icc (0 : ℝ) (1-1/16) := by norm_num
  have he := (Real.qaryEntropy_strictMonoOn (q:=16) (by norm_num)) hmem hpeak hp
  rw [qary_sixteen_peak] at he
  have hm := mul_lt_mul_of_pos_left he ha
  rw [log_sixteen_eq_four_log_two] at hm
  unfold pairProfileExponent
  nlinarith

end SixBirdsBH.Limits.OptimizedBudget
