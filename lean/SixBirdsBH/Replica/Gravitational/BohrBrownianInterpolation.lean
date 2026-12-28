import SixBirdsBH.Replica.Gravitational.BohrBrownianDyadic

/-! Piecewise linear interpolation of the dyadic increment arrays.
The correction at each refinement level occupies disjoint old cells. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

private def childOffset (b : Bool) : ℕ := if b then 1 else 0

private def childrenIndex : ℕ × Bool ≃ ℕ where
  toFun p := 2*p.1 + childOffset p.2
  invFun k := (k/2, decide (k%2 = 1))
  left_inv := by
    rintro ⟨k,b⟩
    cases b <;> simp [childOffset]
    all_goals omega
  right_inv k := by
    simp only [childOffset, decide_eq_true_eq]
    split_ifs <;> omega

/-- The order on the dyadic cells at a fixed level. -/
def dyadicCellIndex : (n : ℕ) → DyadicCell n ≃ ℕ
  | 0 => Equiv.refl _
  | n+1 => ((dyadicCellIndex n).prodCongr (Equiv.refl Bool)).trans childrenIndex

private theorem index_of_child (n : ℕ) (k : ℕ) (b : Bool) :
    (dyadicCellIndex (n+1)).symm (2*k + childOffset b) = ((dyadicCellIndex n).symm k,b) := by
  apply (dyadicCellIndex (n+1)).injective
  rw [Equiv.apply_symm_apply]
  change 2*k + childOffset b = 2*((dyadicCellIndex n) ((dyadicCellIndex n).symm k)) + childOffset b
  rw [Equiv.apply_symm_apply]

/-- The fraction of one interval traversed by an interpolating path. -/
def dyadicRamp (x : ℝ) : ℝ := min 1 (max 0 x)

/-- The interpolation difference is proportional to the midpoint hat. -/
def dyadicHat (x : ℝ) : ℝ := dyadicRamp (2*x) - dyadicRamp (2*x-1)

private theorem dyadicRamp_split (x : ℝ) :
    dyadicRamp (2*x) + dyadicRamp (2*x-1) = 2*dyadicRamp x := by
  simp only [dyadicRamp, min_def, max_def]
  split_ifs <;> linarith

private theorem dyadicHat_support {x : ℝ} (h : dyadicHat x ≠ 0) : x ∈ Ioo (0:ℝ) 1 := by
  constructor <;> by_contra! hx <;> apply h <;>
    simp only [dyadicHat, dyadicRamp, min_def, max_def] <;> split_ifs <;> linarith

private theorem dyadicHat_abs_le (x : ℝ) : |dyadicHat x| ≤ 1 := by
  simp only [dyadicHat, dyadicRamp, min_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The piecewise linear interpolation through the cells up to radius-time
`R`. The cutoff fixes the finite sum and leaves the path unchanged below `R`
when it is increased. -/
def dyadicInterpolation (R n : ℕ) (w : DyadicNoise) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (R*2^n), dyadicRamp ((2:ℝ)^n*t-k) * dyadicIncrement n ((dyadicCellIndex n).symm k) w

/-- Every sample interpolant is continuous in time. -/
theorem dyadicInterpolation_continuous (R n : ℕ) (w : DyadicNoise) :
    Continuous (dyadicInterpolation R n w) := by
  have hRamp : Continuous dyadicRamp := continuous_const.min (continuous_const.max continuous_id)
  exact continuous_finset_sum _ fun k _ => (hRamp.comp ((continuous_const.mul continuous_id).sub
    continuous_const)).mul continuous_const

private theorem sum_child_pairs (K : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2*K), f i) = ∑ k ∈ Finset.range K, (f (2*k) + f (2*k+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1) = 2*K+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- The exact correction from a single refinement. The coefficient is the
same independently drawn midpoint coordinate used in `dyadicIncrement`. -/
theorem dyadicInterpolation_refine (R n : ℕ) (w : DyadicNoise) (t : ℝ) :
    dyadicInterpolation R (n+1) w t - dyadicInterpolation R n w t =
      ∑ k ∈ Finset.range (R*2^n), dyadicHat ((2:ℝ)^n*t-k) * (w (n+1) ((dyadicCellIndex n).symm k)/2) := by
  unfold dyadicInterpolation
  rw [show R * (2:ℕ)^(n+1) = 2*(R*2^n) by rw [pow_succ]; ac_rfl, sum_child_pairs,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hleft := index_of_child n k false
  have hright := index_of_child n k true
  simp only [childOffset, Bool.false_eq_true, if_false, if_true, add_zero] at hleft hright
  rw [hleft,hright]
  let x := (2:ℝ)^n*t-(k:ℝ)
  have hl : (2:ℝ)^(n+1)*t-(2*k:ℕ) = 2*x := by simp [pow_succ, x]; ring
  have hr : (2:ℝ)^(n+1)*t-(2*k+1:ℕ) = 2*x-1 := by simp [pow_succ, x]; ring
  rw [hl,hr]
  simp only [dyadicIncrement, splitIncrement_false, splitIncrement_true,
    Bool.false_eq_true, if_false, if_true, dyadicHat]
  change dyadicRamp (2*x) * (1/2 * (dyadicIncrement n ((dyadicCellIndex n).symm k) w + _)) +
      dyadicRamp (2*x-1) * (1/2 * (dyadicIncrement n ((dyadicCellIndex n).symm k) w - _)) -
      dyadicRamp x * dyadicIncrement n ((dyadicCellIndex n).symm k) w = _
  have h := dyadicRamp_split x
  linear_combination (dyadicIncrement n ((dyadicCellIndex n).symm k) w / 2) * h

/-- Uniform deterministic gain from geometric decay of the old-cell midpoint
coordinates. At any time only a single old cell contributes to the correction. -/
theorem dyadicInterpolation_refine_bound (R n : ℕ) (w : DyadicNoise) {M : ℝ} (hM : 0 ≤ M)
    (hNoise : ∀ k < R*2^n, |w (n+1) ((dyadicCellIndex n).symm k)| ≤ M) (t : ℝ) :
    |dyadicInterpolation R (n+1) w t - dyadicInterpolation R n w t| ≤ M/2 := by
  rw [dyadicInterpolation_refine]
  let H (k : ℕ) := dyadicHat ((2:ℝ)^n*t-k)
  change |∑ k ∈ Finset.range (R*2^n), H k * (w (n+1) ((dyadicCellIndex n).symm k)/2)| ≤ M/2
  have hone (k l : ℕ) (hk : H k ≠ 0) (hl : H l ≠ 0) : k = l := by
    have hK := dyadicHat_support hk
    have hL := dyadicHat_support hl
    rcases lt_trichotomy k l with h | h | h
    · have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast h
      linarith [hK.2,hL.1]
    · exact h
    · have h' : (l:ℝ)+1 ≤ k := by exact_mod_cast h
      linarith [hK.1,hL.2]
  by_cases hex : ∃ k ∈ Finset.range (R*2^n), H k ≠ 0
  · obtain ⟨k,hk,hkn⟩ := hex
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (mul_le_of_le_one_left (by positivity) (dyadicHat_abs_le _)).trans
        (div_le_div_of_nonneg_right (hNoise k (Finset.mem_range.mp hk)) (by norm_num))
    · intro l _ hl
      have hl' : H l = 0 := by
        by_contra hl'
        exact hl (hone l k hl' hkn)
      simp [hl']
  · have hzero : (∑ k ∈ Finset.range (R*2^n), H k * (w (n+1) ((dyadicCellIndex n).symm k)/2)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : H k = 0 := by
        by_contra hn
        exact hex ⟨k,hk,hn⟩
      simp [hk']
    rw [hzero, abs_zero]
    positivity

#print axioms dyadicInterpolation_continuous
#print axioms dyadicInterpolation_refine
#print axioms dyadicInterpolation_refine_bound

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
