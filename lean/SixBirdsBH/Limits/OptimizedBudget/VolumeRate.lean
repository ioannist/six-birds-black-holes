import SixBirdsBH.Limits.OptimizedBudget.BallEntropy
import SixBirdsBH.Limits.OptimizedBudget.ProfileRoot
import Mathlib.Analysis.SpecificLimits.Basic

/-! Logarithmic rate of the SAME finite nonzero Pauli-ball volume+1.
The supplied hypotheses specify only the size/time/budget regime; the volume
rate is derived from the proved finite entropy sandwich. No source, ensemble,
optimized-budget limit, or empirical-law identification is asserted here. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

def volumeEntropyRate (N t b : ℕ) : ℝ :=
  (t : ℝ)/N*Real.log 4+((N-t : ℕ) : ℝ)/N*
    Real.qaryEntropy 4 ((b : ℝ)/(N-t : ℕ))

/-- The finite entropy sandwich returned through the actual logarithm. -/
theorem volume_log_sandwich (N t b : ℕ) (hh : 0<N-t) (hb : b≤N-t)
    (hfrac : (b : ℝ)/(N-t : ℕ)≤3/4) :
    volumeEntropyRate N t b-Real.log (((N-t : ℕ) : ℝ)+1)/N ≤
        Real.log ((volume N t b+1 : ℕ) : ℝ)/N ∧
      Real.log ((volume N t b+1 : ℕ) : ℝ)/N ≤
        volumeEntropyRate N t b+Real.log (((N-t : ℕ) : ℝ)+1)/N := by
  have hN : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hs := volume_plus_one_entropy_bounds N t b hh hb hfrac
  let x : ℝ := ((N-t : ℕ) : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/(N-t : ℕ))
  have ha : (0 : ℝ)<(4 : ℝ)^t := by positivity
  have hd : (0 : ℝ)<((N-t : ℕ) : ℝ)+1 := by positivity
  have hv : (0 : ℝ)<((volume N t b+1 : ℕ) : ℝ) := by positivity
  have hl := Real.log_le_log (div_pos (mul_pos ha (Real.exp_pos x)) hd) hs.1
  have hu := Real.log_le_log hv hs.2
  rw [Real.log_div (mul_ne_zero (ne_of_gt ha) (Real.exp_ne_zero x)) (ne_of_gt hd),
    Real.log_mul (ne_of_gt ha) (Real.exp_ne_zero x),Real.log_pow,Real.log_exp] at hl
  rw [Real.log_mul (mul_ne_zero (ne_of_gt ha) (ne_of_gt hd)) (Real.exp_ne_zero x),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hd),Real.log_pow,Real.log_exp] at hu
  constructor
  · have h := div_le_div_of_nonneg_right hl hN.le
    convert h using 1 <;> unfold volumeEntropyRate x <;> ring
  · have h := div_le_div_of_nonneg_right hu hN.le
    convert h using 1 <;> unfold volumeEntropyRate x <;> ring

/-- The explicit polynomial correction vanishes for every h≤N, including
initial zero sizes. No polynomial-error limit is supplied as a hypothesis. -/
theorem polynomial_log_rate (N h : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,h j≤N j) :
    Tendsto (fun j=>Real.log ((h j : ℝ)+1)/(N j : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun j=>(N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hreal
  have hinv := tendsto_inv_atTop_zero.comp hreal
  have hup : Tendsto (fun j=>(Real.log 2+Real.log (N j))/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div,div_eq_mul_inv,mul_zero,add_zero,Function.comp_apply,id_eq,add_mul] using
      (hinv.const_mul (Real.log 2)).add hlog
  apply squeeze_zero _ _ hup
  · intro j
    exact div_nonneg (Real.log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (h j)])) (Nat.cast_nonneg _)
  · intro j
    by_cases hz:N j=0
    · simp [hz]
    · have hn : (1 : ℝ)≤N j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have hs : (h j : ℝ)+1≤2*(N j : ℝ) := by
        have hj : (h j : ℝ)≤N j := by exact_mod_cast hle j
        linarith
      have hl := Real.log_le_log (by positivity : (0 : ℝ)<(h j : ℝ)+1) hs
      rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (by exact_mod_cast hz)] at hl
      exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

/-- The actual remaining-hole fraction, earned from t≤N rather than a new
independently chosen hole sequence. -/
theorem hole_fraction_limit (N t : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,t j≤N j) (tau : ℝ)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun j=>((N j-t j : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)) := by
  have he := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)).sub ht
  apply he.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
  rw [Nat.cast_sub (hle j),sub_div,div_self hn]

/-- Full macroscopic rate for arbitrary actual Nat sequences. The ratio
b/(N-t), all eventual finite bound hypotheses and vanishing log correction
are DERIVED here. beta=0/endpoints are deliberately outside this theorem. -/
theorem volume_rate (N t b : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,t j≤N j) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<3/4) :
    Tendsto (fun j=>Real.log ((volume (N j) (t j) (b j)+1 : ℕ) : ℝ)/(N j : ℝ))
      atTop (𝓝 (2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau)))) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hhole := hole_fraction_limit N t hN hle tau ht
  have hhp : ∀ᶠ j in atTop,0<N j-t j := by
    filter_upwards [hhole.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have hz : N j-t j=0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hj
  have hratio : Tendsto (fun j=>(b j : ℝ)/(N j-t j : ℕ)) atTop (𝓝 (beta/(1-tau))) := by
    have h := hb.div hhole (ne_of_gt ha)
    apply h.congr'
    filter_upwards [hN.eventually (eventually_ge_atTop 1),hhp] with j hj hholej
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    have hh : ((N j-t j : ℕ) : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hholej
    dsimp only [Pi.div_apply]
    field_simp
  have hent := ((Real.qaryEntropy_continuous (q:=4)).tendsto (beta/(1-tau))).comp hratio
  have hmain : Tendsto (fun j=>volumeEntropyRate (N j) (t j) (b j)) atTop
      (𝓝 (2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau)))) := by
    have hm := (ht.mul_const (Real.log 4)).add (hhole.mul hent)
    have he : tau*Real.log 4+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau)) =
        2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau)) := by
      rw [log_four_eq_two_log_two]
      ring
    rw [he] at hm
    exact hm
  have hpoly := polynomial_log_rate N (fun j=>N j-t j) hN (fun j=>Nat.sub_le _ _)
  have hfinite : ∀ᶠ j in atTop,
      volumeEntropyRate (N j) (t j) (b j)-Real.log (((N j-t j : ℕ) : ℝ)+1)/(N j : ℝ) ≤
        Real.log ((volume (N j) (t j) (b j)+1 : ℕ) : ℝ)/(N j : ℝ) ∧
      Real.log ((volume (N j) (t j) (b j)+1 : ℕ) : ℝ)/(N j : ℝ) ≤
        volumeEntropyRate (N j) (t j) (b j)+Real.log (((N j-t j : ℕ) : ℝ)+1)/(N j : ℝ) := by
    filter_upwards [hhp,hratio.eventually (gt_mem_nhds hbetaTop)] with j hh hj
    have hhR : (0 : ℝ)<((N j-t j : ℕ) : ℝ) := by exact_mod_cast hh
    have hjb : b j≤N j-t j := by
      have hp := (div_lt_iff₀ hhR).mp hj
      exact_mod_cast (show (b j : ℝ)≤((N j-t j : ℕ) : ℝ) by nlinarith)
    exact volume_log_sandwich _ _ _ hh hjb hj.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain.sub hpoly)
    (by simpa only [add_zero] using hmain.add hpoly)
    (hfinite.mono fun j hj=>hj.1) (hfinite.mono fun j hj=>hj.2)

end SixBirdsBH.Limits.OptimizedBudget
