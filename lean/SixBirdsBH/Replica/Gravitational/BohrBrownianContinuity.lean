import SixBirdsBH.Replica.Gravitational.BohrBrownianInterpolation
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Almost sure convergence of the dyadic interpolants on every compact
interval. The Gaussian fourth moment, union bound, and summability all
use the same midpoint coordinates as the finite refinement. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

private def standardFourth : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (|x|^4) ∂gaussianReal 0 1

private theorem standardFourth_lt_top : standardFourth < ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa only [standardFourth, id_eq, Real.norm_eq_abs] using h.lintegral_lt_top

private theorem gaussian_fourth (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (|x|^4) ∂gaussianReal 0 v = (↑(v^2) : ℝ≥0∞)*standardFourth := by
  let s := Real.sqrt (v : ℝ)
  have hs : s^2 = v := Real.sq_sqrt v.coe_nonneg
  have hm : (gaussianReal 0 1).map (fun x => s*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.coe_injective hs
  rw [← hm, lintegral_map (by fun_prop) (by fun_prop)]
  have hP (x : ℝ) : ENNReal.ofReal (|s*x|^4) = (↑(v^2) : ℝ≥0∞)*ENNReal.ofReal (|x|^4) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show s^4 = (v : ℝ)^2 by rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, hs],
      ENNReal.ofReal_mul (sq_nonneg _), ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  simp_rw [hP]
  exact lintegral_const_mul _ (by fun_prop)

/-- A fixed ratio whose fourth power beats the number of midpoint cells. -/
def midpointThreshold (n : ℕ) : ℝ≥0 := (9/10)^n

private theorem midpointThreshold_pos (n : ℕ) : 0 < midpointThreshold n := by
  unfold midpointThreshold
  positivity

private theorem midpoint_tail (n : ℕ) (i : DyadicCell n) :
    dyadicWienerMeasure {w | (midpointThreshold n : ℝ) < |w (n+1) i|} ≤
      ((↑((dyadicLength n)^2) : ℝ≥0∞) * standardFourth) / ↑((midpointThreshold n)^4) := by
  let f (w : DyadicNoise) := ENNReal.ofReal (|w (n+1) i|^4)
  have hcoord : Measurable (fun w : DyadicNoise => w (n+1) i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply (n+1))
  have hf : Measurable f := by unfold f; fun_prop
  have hI : ∫⁻ w, f w ∂dyadicWienerMeasure = (↑((dyadicLength n)^2) : ℝ≥0∞)*standardFourth := by
    unfold f
    rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (|x|^4)) (by fun_prop) hcoord,
      dyadic_midpoint_law, gaussian_fourth]
  have he : (↑((midpointThreshold n)^4) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos (midpointThreshold_pos n) 4).ne'
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hf.aemeasurable he ENNReal.coe_ne_top).trans_eq ?_)
  · intro w hw
    change (↑((midpointThreshold n)^4) : ℝ≥0∞) ≤ ENNReal.ofReal (|w (n+1) i|^4)
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (midpointThreshold n).coe_nonneg hw.le 4)
  · rw [hI]

private def badMidpoint (R n : ℕ) : Set DyadicNoise :=
  {w | ∃ k < R*2^n, (midpointThreshold n : ℝ) < |w (n+1) ((dyadicCellIndex n).symm k)|}

private def midpointTailRatio : ℝ≥0 := ((2:ℝ≥0)⁻¹) / (9/10)^4

private theorem midpointTailRatio_lt_one : midpointTailRatio < 1 := by
  exact_mod_cast (show (((2:ℝ)⁻¹)/(9/10)^4) < 1 by norm_num)

private theorem badMidpoint_bound (R n : ℕ) :
    dyadicWienerMeasure (badMidpoint R n) ≤
      (R:ℝ≥0∞) * standardFourth * (↑midpointTailRatio : ℝ≥0∞)^n := by
  have hs : badMidpoint R n = ⋃ k ∈ Finset.range (R*2^n),
      {w : DyadicNoise | (midpointThreshold n : ℝ) < |w (n+1) ((dyadicCellIndex n).symm k)|} := by
    ext w
    simp [badMidpoint]
  rw [hs]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ =>
    midpoint_tail n ((dyadicCellIndex n).symm k)).trans_eq ?_)
  have hden : (midpointThreshold n)^4 ≠ 0 := (pow_pos (midpointThreshold_pos n) 4).ne'
  have hscalar : (2:ℝ≥0)^n * (dyadicLength n)^2 / (midpointThreshold n)^4 = midpointTailRatio^n := by
    unfold midpointTailRatio dyadicLength midpointThreshold
    have hpow (x : ℝ≥0) (m : ℕ) : (x^n)^m = (x^m)^n := by
      rw [← pow_mul, Nat.mul_comm n m, pow_mul]
    rw [hpow _ 2, hpow _ 4, ← mul_pow, ← div_pow]
    congr 2
    norm_num
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  calc
    _ = (R:ℝ≥0∞) * standardFourth *
        ((2:ℝ≥0∞)^n * (↑((dyadicLength n)^2) : ℝ≥0∞) / ↑((midpointThreshold n)^4)) := by
      push_cast
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hscalar
      simp only [ENNReal.coe_div hden, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.coe_ofNat] at h ⊢
      rw [h]

/-- On each bounded time interval all sufficiently fine midpoint corrections
are bounded by one common geometric sequence, on almost every draw. -/
theorem dyadic_midpoints_ae_bound (R : ℕ) :
    ∀ᵐ w ∂dyadicWienerMeasure, ∀ᶠ n in atTop,
      ∀ k < R*2^n, |w (n+1) ((dyadicCellIndex n).symm k)| ≤ (midpointThreshold n : ℝ) := by
  have hgeo : ∑' n : ℕ, (↑midpointTailRatio : ℝ≥0∞)^n < ∞ :=
    tsum_geometric_lt_top.mpr (by exact_mod_cast midpointTailRatio_lt_one)
  have hsum : ∑' n, dyadicWienerMeasure (badMidpoint R n) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum (badMidpoint_bound R)).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top R) standardFourth_lt_top) hgeo
  filter_upwards [ae_finite_setOf_mem hsum] with w hw
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hw.eventually_cofinite_notMem] with n hn
  exact fun k hk => le_of_not_gt fun h => hn ⟨k,hk,h⟩

/-- Every fixed compact interpolation has a uniform continuous limit on a
draw satisfying its eventual geometric midpoint bound. -/
theorem dyadicInterpolation_uniform_limit (R : ℕ) (w : DyadicNoise)
    (h : ∀ᶠ n in atTop, ∀ k < R*2^n, |w (n+1) ((dyadicCellIndex n).symm k)| ≤
      (midpointThreshold n : ℝ)) :
    ∃ B : ℝ → ℝ, TendstoUniformly (fun n => dyadicInterpolation R n w) B atTop ∧ Continuous B := by
  let F (n : ℕ) (t : ℝ) := dyadicInterpolation R (n+1) w t - dyadicInterpolation R n w t
  have hg : Summable (fun n => (midpointThreshold n : ℝ)/2) := by
    simpa only [midpointThreshold, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).div_const (2:ℝ)
  have hBound : ∀ᶠ n in atTop, ∀ x ∈ (univ : Set ℝ), ‖F n x‖ ≤ (midpointThreshold n : ℝ)/2 :=
    h.mono fun n hn x _ => by
      simpa only [Real.norm_eq_abs] using dyadicInterpolation_refine_bound R n w
        (midpointThreshold n).coe_nonneg hn x
  have hconv := tendstoUniformlyOn_tsum_nat_eventually hg hBound
  rw [tendstoUniformlyOn_univ] at hconv
  have hTel (n : ℕ) (x : ℝ) :
      (∑ j ∈ Finset.range n, F j x) = dyadicInterpolation R n w x - dyadicInterpolation R 0 w x :=
    Finset.sum_range_sub (fun k => dyadicInterpolation R k w x) n
  let B (x : ℝ) := (∑' j, F j x) + dyadicInterpolation R 0 w x
  have hconst : TendstoUniformly (fun _ : ℕ => dyadicInterpolation R 0 w)
      (dyadicInterpolation R 0 w) atTop :=
    fun _ hu => Eventually.of_forall fun _ _ => refl_mem_uniformity hu
  have hU : TendstoUniformly (fun n => dyadicInterpolation R n w) B atTop := by
    have hSeq : ((fun N x => ∑ j ∈ Finset.range N, F j x) + fun _ => dyadicInterpolation R 0 w) =
        (fun n => dyadicInterpolation R n w) := by
      funext n x
      simp only [Pi.add_apply, hTel, sub_add_cancel]
    have hsum := hconv.add hconst
    rw [hSeq] at hsum
    exact hsum
  exact ⟨B,hU,hU.continuous (Eventually.of_forall fun n => (dyadicInterpolation_continuous R n w)).frequently⟩

private theorem dyadicInterpolation_cutoff_le {R S n : ℕ} (hRS : R ≤ S)
    (w : DyadicNoise) {t : ℝ} (ht : t ≤ R) :
    dyadicInterpolation R n w t = dyadicInterpolation S n w t := by
  unfold dyadicInterpolation
  refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.mul_le_mul_right _ hRS)) ?_
  intro k _ hkr
  have hk : (R*2^n : ℕ) ≤ k := Nat.le_of_not_gt (fun h => hkr (Finset.mem_range.mpr h))
  have h' : (2:ℝ)^n*t ≤ k := (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      (show ((R*2^n : ℕ):ℝ) ≤ k from by exact_mod_cast hk))
  simp [dyadicRamp, max_eq_left (sub_nonpos.mpr h')]

private theorem dyadicInterpolation_cutoff {R S n : ℕ} (w : DyadicNoise) {t : ℝ}
    (hR : t ≤ R) (hS : t ≤ S) : dyadicInterpolation R n w t = dyadicInterpolation S n w t := by
  rcases le_total R S with h | h
  · exact dyadicInterpolation_cutoff_le h w hR
  · exact (dyadicInterpolation_cutoff_le h w hS).symm

private theorem measurable_badMidpoint (R n : ℕ) : MeasurableSet (badMidpoint R n) := by
  have hs : badMidpoint R n = ⋃ k ∈ Finset.range (R*2^n),
      {w : DyadicNoise | (midpointThreshold n : ℝ) < |w (n+1) ((dyadicCellIndex n).symm k)|} := by
    ext w
    simp [badMidpoint]
  rw [hs]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (((measurable_pi_apply ((dyadicCellIndex n).symm k)).comp (measurable_pi_apply (n+1))).abs)

/-- Draws with geometric midpoint bounds on every bounded interval. -/
def dyadicGood : Set DyadicNoise := ⋂ R : ℕ, ⋃ N : ℕ, ⋂ n ∈ Ici N, (badMidpoint R n)ᶜ

private theorem measurable_dyadicGood : MeasurableSet dyadicGood :=
  MeasurableSet.iInter fun R => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (measurable_badMidpoint R n).compl

private theorem mem_dyadicGood (w : DyadicNoise) :
    w ∈ dyadicGood ↔ ∀ R : ℕ, ∀ᶠ n in atTop,
      ∀ k < R*2^n, |w (n+1) ((dyadicCellIndex n).symm k)| ≤ (midpointThreshold n : ℝ) := by
  simp only [dyadicGood, mem_iInter, mem_iUnion, mem_Ici, mem_compl_iff,
    badMidpoint, mem_setOf_eq, not_exists, not_and, not_lt, eventually_atTop]

theorem dyadicGood_ae : ∀ᵐ w ∂dyadicWienerMeasure, w ∈ dyadicGood := by
  simp only [mem_dyadicGood, ae_all_iff]
  exact dyadic_midpoints_ae_bound

/-- The coherent dyadic interpolation limit, extended by the zero path on
the measurable null set where the common geometric bounds fail. -/
def dyadicWienerPath (t : ℝ) (w : DyadicNoise) : ℝ := by
  classical
  exact if w ∈ dyadicGood then limsup (fun n => dyadicInterpolation (⌈t⌉₊+1) n w t) atTop else 0

theorem dyadicWienerPath_measurable (t : ℝ) : Measurable (dyadicWienerPath t) := by
  unfold dyadicWienerPath
  apply Measurable.ite measurable_dyadicGood _ measurable_const
  apply Measurable.limsup
  intro n
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_increment n _)

theorem dyadicWienerPath_limit {w : DyadicNoise} (hw : w ∈ dyadicGood) (R : ℕ) :
    TendstoUniformlyOn (fun n => dyadicInterpolation R n w) (fun t => dyadicWienerPath t w) atTop
      (Iic (R:ℝ)) := by
  obtain ⟨B,hB,_⟩ := dyadicInterpolation_uniform_limit R w ((mem_dyadicGood w).mp hw R)
  apply hB.tendstoUniformlyOn.congr_right
  intro t ht
  have hT : t ≤ ((⌈t⌉₊+1 : ℕ):ℝ) := (Nat.le_ceil t).trans (by norm_cast; omega)
  have hEq : (fun n => dyadicInterpolation (⌈t⌉₊+1) n w t) =
      fun n => dyadicInterpolation R n w t :=
    funext fun _ => dyadicInterpolation_cutoff w hT ht
  simp only [dyadicWienerPath, if_pos hw, hEq, (hB.tendsto_at t).limsup_eq]

theorem dyadicWienerPath_continuous (w : DyadicNoise) : Continuous (fun t => dyadicWienerPath t w) := by
  by_cases hw : w ∈ dyadicGood
  · rw [continuous_iff_continuousAt]
    intro t
    let R := ⌈t⌉₊+1
    have ht : t < (R:ℝ) := (Nat.le_ceil t).trans_lt (by dsimp [R]; norm_cast; omega)
    have h := (dyadicWienerPath_limit hw R).continuousOn
      (Eventually.of_forall fun n => (dyadicInterpolation_continuous R n w).continuousOn).frequently
    exact (h t ht.le).continuousAt (Iic_mem_nhds ht)
  · simp only [dyadicWienerPath, if_neg hw]
    exact continuous_const

theorem dyadicWienerPath_zero (w : DyadicNoise) : dyadicWienerPath 0 w = 0 := by
  have hzero (n R : ℕ) : dyadicInterpolation R n w 0 = 0 := by
    unfold dyadicInterpolation
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [dyadicRamp]
  by_cases hw : w ∈ dyadicGood
  · simp [dyadicWienerPath, hw, hzero]
  · simp [dyadicWienerPath, hw]

#print axioms dyadic_midpoints_ae_bound
#print axioms dyadicInterpolation_uniform_limit
#print axioms dyadicGood_ae
#print axioms dyadicWienerPath_measurable
#print axioms dyadicWienerPath_limit
#print axioms dyadicWienerPath_continuous
#print axioms dyadicWienerPath_zero

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
