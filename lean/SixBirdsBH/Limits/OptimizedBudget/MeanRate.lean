import SixBirdsBH.Limits.OptimizedBudget.VolumeRate
import SixBirdsBH.Limits.OptimizedBudget.MeanGrowth

/-! The actual nonzero Pauli-ball mean exponent. Both identity subtractions
are paid explicitly. The blank fraction is derived from the physical size
equation, not supplied as a desired mean or budget limit. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

private theorem four_pow_ge_four (n : ℕ) (hn : 0<n) : 4≤4^n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℕ)≤4) (show 1≤n by omega)

theorem volume_pos_of_positive_time (N t b : ℕ) (ht : 0<t) : 0<volume N t b := by
  have hs : 1≤∑ j ∈ Finset.range (b+1), (N-t).choose j*3^j := by
    have h := Finset.single_le_sum (f:=fun j : ℕ=>(N-t).choose j*3^j)
      (fun j _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0<b+1))
    simpa only [Nat.choose_zero_right,pow_zero,mul_one] using h
  have hm := Nat.mul_le_mul_left (4^t) hs
  have hp := four_pow_ge_four t ht
  simp only [Nat.mul_one] at hm
  unfold volume
  omega

/-- Removing one identity changes a normalized logarithm by at most log2/N. -/
theorem log_rate_of_succ_rate (N a : ℕ→ℕ) (L : ℝ)
    (hN : Tendsto N atTop atTop) (ha : ∀j,0<a j)
    (hr : Tendsto (fun j=>Real.log ((a j+1 : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun j=>Real.log (a j : ℝ)/(N j : ℝ)) atTop (𝓝 L) := by
  have hn : Tendsto (fun j=>(N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have he : Tendsto (fun j=>Real.log 2/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hr.sub he) hr
  · intro j
    have hp : (0 : ℝ)<a j := by exact_mod_cast ha j
    have h1 : (1 : ℝ)≤a j := by exact_mod_cast ha j
    have hb : ((a j+1 : ℕ) : ℝ)≤2*(a j : ℝ) := by push_cast; linarith
    have hl := Real.log_le_log (by positivity : (0 : ℝ)<((a j+1 : ℕ) : ℝ)) hb
    rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (ne_of_gt hp)] at hl
    dsimp only
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro j
    have hp : (0 : ℝ)<a j := by exact_mod_cast ha j
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hp (by push_cast; linarith)) (Nat.cast_nonneg _)

/-- The exact nonzero-label denominator has the full exponential rate. -/
theorem nonzero_label_log_rate (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (hp : ∀j,0<N j) :
    Tendsto (fun j=>Real.log ((4^(N j)-1 : ℕ) : ℝ)/(N j : ℝ))
      atTop (𝓝 (Real.log 4)) := by
  apply log_rate_of_succ_rate N (fun j=>4^(N j)-1) (Real.log 4) hN
  · intro j
    have h := four_pow_ge_four (N j) (hp j)
    omega
  · have he (j : ℕ) :
        Real.log ((4^(N j)-1+1 : ℕ) : ℝ)/(N j : ℝ)=Real.log 4 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow]
      norm_num only [Nat.cast_ofNat]
      rw [Real.log_pow]
      have hz : (N j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (hp j)
      field_simp
    simpa only [he] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ=>Real.log 4) atTop (𝓝 (Real.log 4)))

theorem volumeMean_pos (N t z b : ℕ) (hN : 0<N) (ht : 0<t) :
    0<volumeMean N t z b := by
  rw [volumeMean_eq_nat]
  have hv := volume_pos_of_positive_time N t b ht
  have hd : 0<4^N-1 := by have h:=four_pow_ge_four N hN; omega
  positivity

theorem volumeMean_log_identity (N t z b : ℕ) (hN : 0<N) (ht : 0<t) :
    Real.log (volumeMean N t z b) =
      (z : ℝ)*Real.log 2+Real.log (volume N t b : ℝ)-
        Real.log ((4^N-1 : ℕ) : ℝ) := by
  have hv : (0 : ℝ)<(volume N t b : ℝ) := by
    exact_mod_cast volume_pos_of_positive_time N t b ht
  have hd : (0 : ℝ)<((4^N-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0<4^N-1 by have h:=four_pow_ge_four N hN; omega)
  rw [volumeMean_eq_nat,Real.log_div (by positivity) (ne_of_gt hd),
    Real.log_mul (by positivity) (ne_of_gt hv),Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.log_pow]

/-- The blank density is earned from N=1+k+z and the formation density. -/
theorem blank_fraction_limit (N k z : ℕ→ℕ) (kappa : ℝ)
    (hN : Tendsto N atTop atTop) (hp : ∀j,0<N j)
    (hsize : ∀j,N j=1+k j+z j)
    (hk : Tendsto (fun j=>(k j : ℝ)/(N j : ℝ)) atTop (𝓝 kappa)) :
    Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)) := by
  have hi : Tendsto (fun j=>(N j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hh := ((tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)).sub hi).sub hk
  simp only [sub_zero] at hh
  apply hh.congr
  intro j
  have hz : (N j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (hp j)
  have hs : (N j : ℝ)=1+(k j : ℝ)+(z j : ℝ) := by exact_mod_cast hsize j
  field_simp
  nlinarith

/-- No mean-rate assumption: the actual nonzero-volume mean rate is derived
from the size/time/formation/budget regime and the proved entropy sandwich. -/
theorem volumeMean_log_rate (N t z b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto N atTop atTop) (hp : ∀j,0<N j) (htp : ∀j,0<t j)
    (hle : ∀j,t j≤N j) (htau : tau<1)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<3/4) :
    Tendsto (fun j=>Real.log (volumeMean (N j) (t j) (z j) (b j))/(N j : ℝ))
      atTop (𝓝 (profileExponent tau kappa beta)) := by
  have hvp := volume_rate N t b hN hle tau beta htau ht hb hbeta hbetaTop
  have hv := log_rate_of_succ_rate N (fun j=>volume (N j) (t j) (b j)) _ hN
    (fun j=>volume_pos_of_positive_time _ _ _ (htp j)) hvp
  have hd := nonzero_label_log_rate N hN hp
  have hm := ((hz.mul_const (Real.log 2)).add hv).sub hd
  have hlim : (1-kappa)*Real.log 2+
      (2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (beta/(1-tau)))-Real.log 4=
      profileExponent tau kappa beta := by
    unfold profileExponent
    rw [log_four_eq_two_log_two]
    ring
  rw [hlim] at hm
  apply hm.congr
  intro j
  rw [volumeMean_log_identity _ _ _ _ (hp j) (htp j)]
  ring

end SixBirdsBH.Limits.OptimizedBudget
