import SixBirdsBH.Limits.OptimizedBudget.BinomialEntropy
import SixBirdsBH.Limits.OptimizedBudget.Ball

/-! Finite q=4 Pauli-ball entropy sandwich. The entropy is measured in NATS.
The last included layer earns the lower bound; q-ary monotonicity bounds
EVERY included layer above. Zero radius is included, with no asymptotic claim. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget

def q4PartialSum (h b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (b+1), h.choose j * 3^j

private theorem q4_exp_identity (h b : ℕ) (hh : 0<h) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) =
      Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h)) * (3 : ℝ)^b := by
  have hn : (h : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
  have he : (h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h) =
      (h : ℝ)*Real.binEntropy ((b : ℝ)/h)+(b : ℝ)*Real.log 3 := by
    change (h : ℝ)*(((b : ℝ)/h)*Real.log (3 : ℝ)+Real.binEntropy ((b : ℝ)/h)) = _
    field_simp
    <;> ring
  rw [he,Real.exp_add,Real.exp_nat_mul (Real.log 3) b,
    Real.exp_log (by norm_num : (0 : ℝ)<3)]

/-- Weighted layer estimate at its OWN density, including b=0 and b=h. -/
theorem weighted_layer_entropy_bounds (h b : ℕ) (hh : 0<h) (hb : b≤h) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) / (h+1) ≤
        ((h.choose b*3^b : ℕ) : ℝ) ∧
      ((h.choose b*3^b : ℕ) : ℝ) ≤
        Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) := by
  have hc := choose_entropy_bounds h b hh hb
  have hlo := mul_le_mul_of_nonneg_right hc.1 (by positivity : (0 : ℝ)≤(3 : ℝ)^b)
  have hup := mul_le_mul_of_nonneg_right hc.2 (by positivity : (0 : ℝ)≤(3 : ℝ)^b)
  rw [q4_exp_identity h b hh]
  constructor
  · convert hlo using 1 <;> push_cast <;> ring
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hup

private theorem q4_entropy_mono (h j b : ℕ) (hh : 0<h) (hj : j≤b)
    (hb : (b : ℝ)/h ≤ 3/4) :
    Real.qaryEntropy 4 ((j : ℝ)/h) ≤ Real.qaryEntropy 4 ((b : ℝ)/h) := by
  have hratio : (j : ℝ)/h ≤ (b : ℝ)/h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg h)
  apply (Real.qaryEntropy_strictMonoOn (q:=4) (by decide)).monotoneOn _ _ hratio
  · refine ⟨by positivity,?_⟩
    convert hratio.trans hb using 1 <;> norm_num
  · refine ⟨by positivity,?_⟩
    convert hb using 1 <;> norm_num

/-- Rigorous finite truncated-ball sandwich at densities at most 3/4. The
polynomial factors are explicit; there is no undeclared base-two entropy. -/
theorem truncated_ball_entropy_bounds (h b : ℕ) (hh : 0<h) (hb : b≤h)
    (hfrac : (b : ℝ)/h ≤ 3/4) :
    Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) / (h+1) ≤
        (q4PartialSum h b : ℝ) ∧
      (q4PartialSum h b : ℝ) ≤
        (h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) := by
  constructor
  · have hs : h.choose b*3^b ≤ q4PartialSum h b := by
      unfold q4PartialSum
      exact Finset.single_le_sum (f:=fun j : ℕ=>h.choose j*3^j)
        (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self b))
    exact (weighted_layer_entropy_bounds h b hh hb).1.trans (by exact_mod_cast hs)
  · have hjbound (j : ℕ) (hj : j∈Finset.range (b+1)) :
        ((h.choose j*3^j : ℕ) : ℝ) ≤
          Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) := by
      have hjb : j≤b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (weighted_layer_entropy_bounds h j hh (hjb.trans hb)).2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (q4_entropy_mono h j b hh hjb hfrac) (Nat.cast_nonneg h)))
    calc
      (q4PartialSum h b : ℝ) =
          ∑ j ∈ Finset.range (b+1), ((h.choose j*3^j : ℕ) : ℝ) := by
        simp only [q4PartialSum,Nat.cast_sum]
      _ ≤ ∑ _j ∈ Finset.range (b+1),
          Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) :=
        Finset.sum_le_sum hjbound
      _ = (b+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ (h+1)*Real.exp ((h : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/h)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hb) (Real.exp_nonneg _)

/-- The exact identity term is restored; this is the ACTUAL volume+1. -/
theorem volume_plus_one_eq (N t b : ℕ) :
    volume N t b+1 = 4^t*q4PartialSum (N-t) b := by
  have hs : 1≤q4PartialSum (N-t) b := by
    have h := Finset.single_le_sum (s:=Finset.range (b+1))
      (f:=fun j => (N-t).choose j*3^j) (a:=0) (fun j _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0<b+1))
    simpa only [q4PartialSum,Nat.choose_zero_right,pow_zero,mul_one] using h
  have hp : 1≤4^t*q4PartialSum (N-t) b :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by decide)) hs
  exact Nat.sub_add_cancel hp

/-- Finite upper/lower estimates for Vplus in the SAME natural Pauli volume
used by the original-source first/second-moment budget laws. -/
theorem volume_plus_one_entropy_bounds (N t b : ℕ) (hh : 0<N-t) (hb : b≤N-t)
    (hfrac : (b : ℝ)/(N-t : ℕ) ≤ 3/4) :
    (4 : ℝ)^t * Real.exp (((N-t : ℕ) : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/(N-t : ℕ))) /
        ((N-t : ℕ)+1) ≤ ((volume N t b+1 : ℕ) : ℝ) ∧
      ((volume N t b+1 : ℕ) : ℝ) ≤ (4 : ℝ)^t * ((N-t : ℕ)+1) *
        Real.exp (((N-t : ℕ) : ℝ)*Real.qaryEntropy 4 ((b : ℝ)/(N-t : ℕ))) := by
  rw [volume_plus_one_eq]
  have hs := truncated_ball_entropy_bounds (N-t) b hh hb hfrac
  have hlo := mul_le_mul_of_nonneg_left hs.1 (by positivity : (0 : ℝ)≤(4 : ℝ)^t)
  have hup := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ)≤(4 : ℝ)^t)
  constructor
  · convert hlo using 1 <;> push_cast <;> ring
  · convert hup using 1 <;> push_cast <;> ring

end SixBirdsBH.Limits.OptimizedBudget
