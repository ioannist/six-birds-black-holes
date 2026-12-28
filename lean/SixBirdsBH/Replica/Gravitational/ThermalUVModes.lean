import SixBirdsBH.Replica.CanonicalHalfKernelLimit

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


def regulated (l t : ℝ) (n : ℕ) :=
  Real.log (1+(Real.sin (l*t/2)/Real.sinh (l*((n : ℝ)+1)/2))^2)

def classicalMode (t : ℝ) (n : ℕ) := Real.log (1+(t/((n : ℝ)+1))^2)

/-- The comparison is with the *logarithm* of the classical factor.
Replacing it by a square in the final bound would prevent removing
the initial cutoff at small positive inverse temperatures. -/
theorem comparison (lam t : ℝ) (hlam : 0 < lam) (n : ℕ) :
    0 ≤ regulated lam t n ∧ regulated lam t n ≤ classicalMode t n := by
  let z := lam*((n : ℝ)+1)/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzs : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz.le
  have hs : 0 < Real.sinh z := hz.trans_le hzs
  have hr : |Real.sin (lam*t/2)/Real.sinh z| ≤ |t/((n : ℝ)+1)| := by
    rw [abs_div,abs_of_pos hs,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
    calc
      _ ≤ |lam*t/2|/Real.sinh z :=
        div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le
      _ ≤ |lam*t/2|/z := div_le_div_of_nonneg_left (abs_nonneg _) hz hzs
      _ = _ := by
        rw [abs_div,abs_mul,abs_of_pos hlam,abs_of_pos (by norm_num : (0 : ℝ)<2)]
        unfold z
        field_simp [hlam.ne',show (n : ℝ)+1 ≠ 0 by positivity]
  have hpow := sq_le_sq.mpr hr
  exact ⟨Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)),
    Real.log_le_log (by positivity) (add_le_add le_rfl hpow)⟩

theorem classical_series (t : ℝ) : Summable (classicalMode t) := by
  have hbase : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have he := (hbase.comp_injective (fun i j (h : i+1=j+1) => Nat.add_right_cancel h)).mul_left (t^2)
  have hs : Summable (fun n : ℕ => (t/((n:ℝ)+1))^2) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,div_pow,mul_one_div] using he
  refine hs.of_nonneg_of_le (fun n => Real.log_nonneg
    (le_add_of_nonneg_right (sq_nonneg _))) (fun n => ?_)
  unfold classicalMode
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

def gamma (t : ℝ) := Real.exp (-(∑' n, classicalMode t n))

theorem gamma_lower (hl : 0 < l) (t : ℝ) :
    gamma t ≤ canonicalQGammaModSq l 1 t := by
  have hs := (classical_series t).of_nonneg_of_le (fun n => (comparison l t hl n).1)
    (fun n => (comparison l t hl n).2)
  have hu := hs.tsum_le_tsum (fun n => (comparison l t hl n).2) (classical_series t)
  unfold gamma canonicalQGammaModSq
  rw [canonical_log_q_gamma_one,mul_zero,zero_sub]
  exact Real.exp_le_exp.mpr (neg_le_neg hu)

theorem gamma_lim (t : ℝ) :
    Tendsto (fun l => canonicalQGammaModSq l 1 t) (𝓝[>] (0:ℝ)) (𝓝 (gamma t)) := by
  have hs : Tendsto (fun l => ∑' n, regulated l t n) (𝓝[>] (0:ℝ))
      (𝓝 (∑' n, classicalMode t n)) := canonical_q_gamma_mode_sum_tendsto 1 t one_pos
  unfold canonicalQGammaModSq
  simp only [canonical_log_q_gamma_one,mul_zero,zero_sub]
  exact Real.continuous_exp.continuousAt.tendsto.comp hs.neg

#print axioms comparison
#print axioms classical_series
#print axioms gamma_lower
#print axioms gamma_lim
end SixBirdsBH.Replica.Gravitational.ThermalUV
