import SixBirdsBH.Limits.OptimizedBudget.BinomialEntropy
import SixBirdsBH.Limits.OptimizedBudget.PairBall
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate

/-! Finite q=16 Pauli-ball entropy sandwich. The entropy is measured in NATS.
The last included layer earns the lower bound; q-ary monotonicity bounds
EVERY included layer above. Zero radius is included, with no asymptotic claim. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget

def q16PartialSum (h b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (b+1), h.choose j * 15^j

private theorem q16_exp_identity (h b : ℕ) (hh : 0<h) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) =
      Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h)) * (15 : ℝ)^b := by
  have hn : (h : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
  have he : (h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h) =
      (h : ℝ)*Real.binEntropy ((b : ℝ)/h)+(b : ℝ)*Real.log 15 := by
    change (h : ℝ)*(((b : ℝ)/h)*Real.log (15 : ℝ)+Real.binEntropy ((b : ℝ)/h)) = _
    field_simp
    <;> ring
  rw [he,Real.exp_add,Real.exp_nat_mul (Real.log 15) b,
    Real.exp_log (by norm_num : (0 : ℝ)<15)]

/-- Weighted layer estimate at its OWN density, including b=0 and b=h. -/
theorem pair_weighted_layer_entropy_bounds (h b : ℕ) (hh : 0<h) (hb : b≤h) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) / (h+1) ≤
        ((h.choose b*15^b : ℕ) : ℝ) ∧
      ((h.choose b*15^b : ℕ) : ℝ) ≤
        Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) := by
  have hc := choose_entropy_bounds h b hh hb
  have hlo := mul_le_mul_of_nonneg_right hc.1 (by positivity : (0 : ℝ)≤(15 : ℝ)^b)
  have hup := mul_le_mul_of_nonneg_right hc.2 (by positivity : (0 : ℝ)≤(15 : ℝ)^b)
  rw [q16_exp_identity h b hh]
  constructor
  · convert hlo using 1 <;> push_cast <;> ring
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hup

private theorem q16_entropy_mono (h j b : ℕ) (hh : 0<h) (hj : j≤b)
    (hb : (b : ℝ)/h ≤ 15/16) :
    Real.qaryEntropy 16 ((j : ℝ)/h) ≤ Real.qaryEntropy 16 ((b : ℝ)/h) := by
  have hratio : (j : ℝ)/h ≤ (b : ℝ)/h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg h)
  apply (Real.qaryEntropy_strictMonoOn (q:=16) (by decide)).monotoneOn _ _ hratio
  · refine ⟨by positivity,?_⟩
    convert hratio.trans hb using 1 <;> norm_num
  · refine ⟨by positivity,?_⟩
    convert hb using 1 <;> norm_num

/-- Rigorous finite truncated-ball sandwich at densities at most 15/16. The
polynomial factors are explicit; there is no undeclared base-two entropy. -/
theorem pair_truncated_entropy_bounds (h b : ℕ) (hh : 0<h) (hb : b≤h)
    (hfrac : (b : ℝ)/h ≤ 15/16) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) / (h+1) ≤
        (q16PartialSum h b : ℝ) ∧
      (q16PartialSum h b : ℝ) ≤
        (h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) := by
  constructor
  · have hs : h.choose b*15^b ≤ q16PartialSum h b := by
      unfold q16PartialSum
      exact Finset.single_le_sum (f:=fun j : ℕ=>h.choose j*15^j)
        (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self b))
    exact (pair_weighted_layer_entropy_bounds h b hh hb).1.trans (by exact_mod_cast hs)
  · have hjbound (j : ℕ) (hj : j∈Finset.range (b+1)) :
        ((h.choose j*15^j : ℕ) : ℝ) ≤
          Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) := by
      have hjb : j≤b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (pair_weighted_layer_entropy_bounds h j hh (hjb.trans hb)).2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (q16_entropy_mono h j b hh hjb hfrac) (Nat.cast_nonneg h)))
    calc
      (q16PartialSum h b : ℝ) =
          ∑ j ∈ Finset.range (b+1), ((h.choose j*15^j : ℕ) : ℝ) := by
        simp only [q16PartialSum,Nat.cast_sum]
      _ ≤ ∑ _j ∈ Finset.range (b+1),
          Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) :=
        Finset.sum_le_sum hjbound
      _ = (b+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ (h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/h)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hb) (Real.exp_nonneg _)

theorem pair_volume_pos (N t b : ℕ) : 0<PairBall.volume N t b := by
  have hs : 1≤q16PartialSum (N-t) b := by
    have h := Finset.single_le_sum (s:=Finset.range (b+1))
      (f:=fun j : ℕ=>(N-t).choose j*15^j) (a:=0) (fun j _=>Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0<b+1))
    simpa only [q16PartialSum,Nat.choose_zero_right,pow_zero,mul_one] using h
  change 0<16^t*q16PartialSum (N-t) b
  exact Nat.mul_pos (by positivity) (by omega)

/-- No identity is subtracted in the actual pair carrier. -/
theorem pair_volume_entropy_bounds (N t b : ℕ) (hh : 0<N-t) (hb : b≤N-t)
    (hfrac : (b : ℝ)/(N-t : ℕ)≤15/16) :
    (16 : ℝ)^t*Real.exp (((N-t : ℕ) : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/(N-t : ℕ))) /
        ((N-t : ℕ)+1) ≤ (PairBall.volume N t b : ℝ) ∧
      (PairBall.volume N t b : ℝ) ≤ (16 : ℝ)^t*((N-t : ℕ)+1)*
        Real.exp (((N-t : ℕ) : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/(N-t : ℕ))) := by
  have hs := pair_truncated_entropy_bounds (N-t) b hh hb hfrac
  have hlo := mul_le_mul_of_nonneg_left hs.1 (by positivity : (0 : ℝ)≤(16 : ℝ)^t)
  have hup := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ)≤(16 : ℝ)^t)
  constructor
  · convert hlo using 1 <;> (try simp only [PairBall.volume,q16PartialSum]) <;> push_cast <;> ring
  · convert hup using 1 <;> (try simp only [PairBall.volume,q16PartialSum]) <;> push_cast <;> ring

def pairEntropyRate (N t b : ℕ) : ℝ :=
  (t : ℝ)/N*Real.log 16+((N-t : ℕ) : ℝ)/N*
    Real.qaryEntropy 16 ((b : ℝ)/(N-t : ℕ))

theorem pair_volume_log_sandwich (N t b : ℕ) (hh : 0<N-t) (hb : b≤N-t)
    (hfrac : (b : ℝ)/(N-t : ℕ)≤15/16) :
    pairEntropyRate N t b-Real.log (((N-t : ℕ) : ℝ)+1)/N ≤
        Real.log (PairBall.volume N t b : ℝ)/N ∧
      Real.log (PairBall.volume N t b : ℝ)/N ≤
        pairEntropyRate N t b+Real.log (((N-t : ℕ) : ℝ)+1)/N := by
  have hN : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hs := pair_volume_entropy_bounds N t b hh hb hfrac
  let x : ℝ := ((N-t : ℕ) : ℝ)*Real.qaryEntropy 16 ((b : ℝ)/(N-t : ℕ))
  have ha : (0 : ℝ)<(16 : ℝ)^t := by positivity
  have hd : (0 : ℝ)<((N-t : ℕ) : ℝ)+1 := by positivity
  have hv : (0 : ℝ)<(PairBall.volume N t b : ℝ) := by exact_mod_cast pair_volume_pos N t b
  have hl := Real.log_le_log (div_pos (mul_pos ha (Real.exp_pos x)) hd) hs.1
  have hu := Real.log_le_log hv hs.2
  rw [Real.log_div (mul_ne_zero (ne_of_gt ha) (Real.exp_ne_zero x)) (ne_of_gt hd),
    Real.log_mul (ne_of_gt ha) (Real.exp_ne_zero x),Real.log_pow,Real.log_exp] at hl
  rw [Real.log_mul (mul_ne_zero (ne_of_gt ha) (ne_of_gt hd)) (Real.exp_ne_zero x),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hd),Real.log_pow,Real.log_exp] at hu
  constructor
  · have h := div_le_div_of_nonneg_right hl hN.le
    convert h using 1 <;> unfold pairEntropyRate x <;> ring
  · have h := div_le_div_of_nonneg_right hu hN.le
    convert h using 1 <;> unfold pairEntropyRate x <;> ring

theorem log_sixteen_eq_four_log_two : Real.log 16=4*Real.log 2 := by
  rw [show (16 : ℝ)=(2 : ℝ)^4 by norm_num,Real.log_pow]
  norm_num

open scoped Topology
open Filter

/-- The actual pair volume's rate follows from the finite sandwich. Only
size/time/budget scaling hypotheses are supplied, never a volume limit. -/
theorem pair_volume_rate (N t b : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,t j≤N j) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j=>(t j : ℝ)/(N j : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<15/16) :
    Tendsto (fun j=>Real.log (PairBall.volume (N j) (t j) (b j) : ℝ)/(N j : ℝ))
      atTop (𝓝 (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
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
  have hent := ((Real.qaryEntropy_continuous (q:=16)).tendsto (beta/(1-tau))).comp hratio
  have hmain : Tendsto (fun j=>pairEntropyRate (N j) (t j) (b j)) atTop
      (𝓝 (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
    have hm := (ht.mul_const (Real.log 16)).add (hhole.mul hent)
    have he : tau*Real.log 16+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)) =
        4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)) := by
      rw [log_sixteen_eq_four_log_two]
      ring
    rw [he] at hm
    exact hm
  have hpoly := polynomial_log_rate N (fun j=>N j-t j) hN (fun j=>Nat.sub_le _ _)
  have hfinite : ∀ᶠ j in atTop,
      pairEntropyRate (N j) (t j) (b j)-Real.log (((N j-t j : ℕ) : ℝ)+1)/(N j : ℝ) ≤
        Real.log (PairBall.volume (N j) (t j) (b j) : ℝ)/(N j : ℝ) ∧
      Real.log (PairBall.volume (N j) (t j) (b j) : ℝ)/(N j : ℝ) ≤
        pairEntropyRate (N j) (t j) (b j)+Real.log (((N j-t j : ℕ) : ℝ)+1)/(N j : ℝ) := by
    filter_upwards [hhp,hratio.eventually (gt_mem_nhds hbetaTop)] with j hh hj
    have hhR : (0 : ℝ)<((N j-t j : ℕ) : ℝ) := by exact_mod_cast hh
    have hjb : b j≤N j-t j := by
      have hp := (div_lt_iff₀ hhR).mp hj
      exact_mod_cast (show (b j : ℝ)≤((N j-t j : ℕ) : ℝ) by nlinarith)
    exact pair_volume_log_sandwich _ _ _ hh hjb hj.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain.sub hpoly)
    (by simpa only [add_zero] using hmain.add hpoly)
    (hfinite.mono fun j hj=>hj.1) (hfinite.mono fun j hj=>hj.2)

end SixBirdsBH.Limits.OptimizedBudget

