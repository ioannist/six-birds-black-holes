import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Finite binomial entropy bounds in NATS, including both endpoints.
The lower bound is earned by proving that b is a mode of the binomial
weights with parameter b/h. No mode or aggregate entropy bound is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget

private def binWeight (h b j : ℕ) : ℝ :=
  (h.choose j : ℝ) * (b : ℝ)^j * ((h-b : ℕ) : ℝ)^(h-j)

private theorem weight_nonneg (h b j : ℕ) : 0 ≤ binWeight h b j := by
  unfold binWeight
  positivity

private theorem weight_sum (h b : ℕ) (hb : b ≤ h) :
    (∑ j ∈ Finset.range (h+1), binWeight h b j) = (h : ℝ)^h := by
  have he : (b : ℝ)+((h-b : ℕ) : ℝ) = h := by
    rw [Nat.cast_sub hb]
    ring
  have hs := (add_pow (b : ℝ) ((h-b : ℕ) : ℝ) h).symm
  rw [he] at hs
  simpa only [binWeight,mul_comm,mul_left_comm,mul_assoc] using hs

private theorem weight_step (h b j : ℕ) (hj : j < h) :
    ((j+1 : ℕ) : ℝ) * ((h-b : ℕ) : ℝ) * binWeight h b (j+1) =
      ((h-j : ℕ) : ℝ) * (b : ℝ) * binWeight h b j := by
  have hc : (h.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) =
      (h.choose j : ℝ) * ((h-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq h j
  have he : h-j = (h-(j+1))+1 := by omega
  have hm := congrArg (fun x : ℝ => x * (b : ℝ)^(j+1) *
    ((h-b : ℕ) : ℝ)^(h-j)) hc
  simpa only [binWeight,he,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hm

private theorem weight_step_up (h b j : ℕ) (hb0 : 0 < b) (hbh : b < h) (hj : j < b) :
    binWeight h b j ≤ binWeight h b (j+1) := by
  have hjh : j < h := hj.trans hbh
  have he := weight_step h b j hjh
  have hd : (0 : ℝ) < ((h-b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hbh
  have ha : (0 : ℝ) < ((j+1 : ℕ) : ℝ) * ((h-b : ℕ) : ℝ) := by positivity
  have hjb : (j : ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hj
  have hc : ((j+1 : ℕ) : ℝ) * ((h-b : ℕ) : ℝ) ≤
      ((h-j : ℕ) : ℝ) * (b : ℝ) := by
    rw [Nat.cast_sub hbh.le,Nat.cast_sub hjh.le]
    push_cast
    have hn : 0 ≤ (h : ℝ) * ((b : ℝ)-((j : ℝ)+1)) :=
      mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr hjb)
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hc (weight_nonneg h b j)
  rw [←he] at hm
  exact le_of_mul_le_mul_left hm ha

private theorem weight_step_down (h b j : ℕ) (hbh : b < h) (hbj : b ≤ j) (hj : j < h) :
    binWeight h b (j+1) ≤ binWeight h b j := by
  have he := weight_step h b j hj
  have hd : (0 : ℝ) < ((h-b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hbh
  have ha : (0 : ℝ) < ((j+1 : ℕ) : ℝ) * ((h-b : ℕ) : ℝ) := by positivity
  have hbj' : (b : ℝ) ≤ j := by exact_mod_cast hbj
  have hc : ((h-j : ℕ) : ℝ) * (b : ℝ) ≤
      ((j+1 : ℕ) : ℝ) * ((h-b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbh.le,Nat.cast_sub hj.le]
    push_cast
    have hn : 0 ≤ (h : ℝ) * ((j : ℝ)-(b : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr hbj')
    have hhb : (b : ℝ) ≤ h := by exact_mod_cast hbh.le
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hc (weight_nonneg h b j)
  rw [←he] at hm
  exact le_of_mul_le_mul_left hm ha

/-- The mode is established by adjacent comparisons on BOTH sides of b. -/
private theorem weight_le_mode (h b j : ℕ) (hb0 : 0 < b) (hbh : b < h) (hj : j ≤ h) :
    binWeight h b j ≤ binWeight h b b := by
  by_cases hjb : j ≤ b
  · have chain : ∀ k : ℕ, ∀ i : ℕ, i+k ≤ b → binWeight h b i ≤ binWeight h b (i+k) := by
      intro k
      induction k with
      | zero => intro i _; simp
      | succ k ih =>
        intro i hik
        have hprev : i+k ≤ b := by omega
        have hstep : i+k < b := by omega
        exact (ih i hprev).trans (by
          simpa only [Nat.add_succ] using weight_step_up h b (i+k) hb0 hbh hstep)
    have he : j+(b-j)=b := Nat.add_sub_of_le hjb
    simpa only [he] using chain (b-j) j (by omega)
  · have chain : ∀ k : ℕ, b+k ≤ h → binWeight h b (b+k) ≤ binWeight h b b := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hkh
        have hprev : b+k ≤ h := by omega
        have hstep : b+k < h := by omega
        have hs : binWeight h b (b+(k+1)) ≤ binWeight h b (b+k) := by
          simpa only [Nat.add_succ] using
            weight_step_down h b (b+k) hbh (by omega) hstep
        exact hs.trans (ih hprev)
    have he : b+(j-b)=j := Nat.add_sub_of_le (by omega : b ≤ j)
    simpa only [he] using chain (j-b) (by omega)

private theorem mode_weight_bounds (h b : ℕ) (hb0 : 0 < b) (hbh : b < h) :
    (h : ℝ)^h / (h+1) ≤ binWeight h b b ∧ binWeight h b b ≤ (h : ℝ)^h := by
  have hs := weight_sum h b hbh.le
  have hup : (h : ℝ)^h ≤ ((h+1 : ℕ) : ℝ)*binWeight h b b := by
    rw [←hs]
    have hm := Finset.sum_le_sum (s:=Finset.range (h+1))
      (fun j hj => weight_le_mode h b j hb0 hbh (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hm
  have hlo : binWeight h b b ≤ (h : ℝ)^h := by
    rw [←hs]
    exact Finset.single_le_sum (fun j _ => weight_nonneg h b j)
      (Finset.mem_range.mpr (by omega : b<h+1))
  refine ⟨?_,hlo⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<h+1)).mpr
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hup

private theorem entropy_exp_ratio (h b : ℕ) (hb0 : 0 < b) (hbh : b < h) :
    Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h)) =
      (h : ℝ)^h / ((b : ℝ)^b * ((h-b : ℕ) : ℝ)^(h-b)) := by
  have hh : (0 : ℝ)<h := by exact_mod_cast hb0.trans hbh
  have hb : (0 : ℝ)<b := by exact_mod_cast hb0
  have hd : (0 : ℝ)<((h-b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hbh
  have hsub : 1-(b : ℝ)/h = ((h-b : ℕ) : ℝ)/h := by
    rw [Nat.cast_sub hbh.le]
    field_simp
    <;> ring
  have helog : (h : ℝ)*Real.binEntropy ((b : ℝ)/h) =
      Real.log ((h : ℝ)^h) - Real.log ((b : ℝ)^b * ((h-b : ℕ) : ℝ)^(h-b)) := by
    rw [Real.binEntropy,hsub,Real.log_inv,Real.log_inv,
      Real.log_div (ne_of_gt hb) (ne_of_gt hh),
      Real.log_div (ne_of_gt hd) (ne_of_gt hh),
      Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_sub hbh.le]
    field_simp
    <;> ring
  rw [helog,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity)]

/-- Exact elementary binomial entropy sandwich. No Stirling approximation,
mode premise, asymptotic limit, or conversion from bits is used. -/
theorem choose_entropy_bounds (h b : ℕ) (hh : 0<h) (hb : b≤h) :
    Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h)) / (h+1) ≤ (h.choose b : ℝ) ∧
      (h.choose b : ℝ) ≤ Real.exp ((h : ℝ)*Real.binEntropy ((b : ℝ)/h)) := by
  by_cases hb0 : b=0
  · subst b
    simp only [Nat.cast_zero,zero_div,Real.binEntropy_zero,mul_zero,Real.exp_zero,Nat.choose_zero_right,Nat.cast_one]
    exact ⟨(div_le_one (by positivity : (0 : ℝ)<h+1)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) h]),le_rfl⟩
  by_cases hbh : b=h
  · subst b
    have hn : (h : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
    simp only [div_self hn,Real.binEntropy_one,mul_zero,Real.exp_zero,Nat.choose_self,Nat.cast_one]
    exact ⟨(div_le_one (by positivity : (0 : ℝ)<h+1)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) h]),le_rfl⟩
  have hbpos : 0<b := Nat.pos_of_ne_zero hb0
  have hbtop : b<h := lt_of_le_of_ne hb hbh
  have hm := mode_weight_bounds h b hbpos hbtop
  have hd : (0 : ℝ)<(b : ℝ)^b*((h-b : ℕ) : ℝ)^(h-b) := by
    have hb' : (0 : ℝ)<b := by exact_mod_cast hbpos
    have hh' : (0 : ℝ)<((h-b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hbtop
    positivity
  rw [entropy_exp_ratio h b hbpos hbtop]
  change (h : ℝ)^h / ((b : ℝ)^b*((h-b : ℕ) : ℝ)^(h-b)) / (h+1) ≤ _ ∧ _ ≤ _
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ)<h+1)).mpr
    apply (div_le_iff₀ hd).mpr
    have hlo := (div_le_iff₀ (by positivity : (0 : ℝ)<h+1)).mp hm.1
    unfold binWeight at hlo
    nlinarith
  · apply (le_div_iff₀ hd).mpr
    simpa only [binWeight,mul_assoc] using hm.2

end SixBirdsBH.Limits.OptimizedBudget
