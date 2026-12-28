import SixBirdsBH.Closure.Smoothness.PacketBounds

/-! Source-specific occupation cutoff for the actual canonical pair.
The covariance/normal Born-law identification and infinite-dimensional
full-reference compression are written constructions, not formalized here.
This leaf checks the covariance algebra, countable Born-tail inequality,
and a concrete finite cutoff. It does not implement a mode sorter/filter.
-/
noncomputable section
open MeasureTheory

namespace SixBirdsBH.Closure.Smoothness.OccupationCutoff

/-- Sum of the two nonnegative EPR variances supplies `hvariance`.
For the actual lambda=1/3 target the inverse-squeezed number is
5/8 times the covariance trace plus 3/4 times its signed cross term minus 1.
No Gaussian assumption is needed for this algebraic implication. -/
theorem source_total_number_bound (tr cross e : ℝ)
    (hvariance : 0 ≤ tr + 2 * cross)
    (hnumber : e = (5 / 8 : ℝ) * tr + (3 / 4 : ℝ) * cross - 1)
    (he : e < (1 / 400 : ℝ)) :
    (tr - 2) / 2 < (201 / 200 : ℝ) := by
  linarith

def occupation (n : ℕ × ℕ) : ℝ := (n.1 : ℝ) + (n.2 : ℝ)

def cutoffFlag (K : ℕ) (n : ℕ × ℕ) : ℝ :=
  if K ≤ n.1 ∨ K ≤ n.2 then 1 else 0

def badProbability (mu : Measure (ℕ × ℕ)) (K : ℕ) : ℝ :=
  ∫ n, cutoffFlag K n ∂mu

private theorem cutoffFlag_integrable
    (mu : Measure (ℕ × ℕ)) [IsProbabilityMeasure mu] (K : ℕ) :
    Integrable (cutoffFlag K) mu := by
  have hs : MeasurableSet {n : ℕ × ℕ | K ≤ n.1 ∨ K ≤ n.2} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hi := (integrable_const (1 : ℝ) :
    Integrable (fun _ : ℕ × ℕ => (1 : ℝ)) mu).indicator hs
  have he : cutoffFlag K =
      {n : ℕ × ℕ | K ≤ n.1 ∨ K ≤ n.2}.indicator (fun _ => (1 : ℝ)) := by
    funext n
    simp only [cutoffFlag, Set.indicator_apply, Set.mem_setOf_eq]
  rw [he]
  exact hi

/-- Actual countable occupation Born distribution, including all tails.
The event is either local mode leaving its first K occupation levels.
No finite sample, numerical cutoff law or desired tail is supplied. -/
theorem occupation_tail_bound
    (mu : Measure (ℕ × ℕ)) [IsProbabilityMeasure mu] (K : ℕ)
    (hK : 0 < K) (hi : Integrable occupation mu) :
    0 ≤ badProbability mu K ∧
      badProbability mu K ≤ (∫ n, occupation n ∂mu) / (K : ℝ) := by
  have hf := cutoffFlag_integrable mu K
  have hn : 0 ≤ badProbability mu K := by
    apply integral_nonneg
    intro n
    unfold cutoffFlag
    split <;> norm_num
  have hb : ∀ n, (K : ℝ) * cutoffFlag K n ≤ occupation n := by
    intro n
    unfold cutoffFlag occupation
    split_ifs with h
    · simp only [mul_one]
      rcases h with ha | ha
      · have hc : (K : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast ha
        linarith [Nat.cast_nonneg (α := ℝ) n.2]
      · have hc : (K : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast ha
        linarith [Nat.cast_nonneg (α := ℝ) n.1]
    · simp only [mul_zero]
      positivity
  have hm := integral_mono (hf.const_mul (K : ℝ)) hi hb
  rw [integral_const_mul] at hm
  change (K : ℝ) * badProbability mu K ≤ _ at hm
  refine ⟨hn, (le_div_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)).mpr ?_⟩
  simpa only [mul_comm] using hm

/-- Two 16-bit occupation registers suffice for this source-class tail.
This is not an implementation or an unrestricted-energy channel bound. -/
theorem actual_source_cutoff
    (mu : Measure (ℕ × ℕ)) [IsProbabilityMeasure mu]
    (hi : Integrable occupation mu)
    (he : (∫ n, occupation n ∂mu) < (201 / 200 : ℝ)) :
    0 ≤ badProbability mu 65536 ∧
      badProbability mu 65536 < (201 / 13107200 : ℝ) := by
  obtain ⟨hn, ht⟩ := occupation_tail_bound mu 65536 (by norm_num) hi
  refine ⟨hn, lt_of_le_of_lt ht ?_⟩
  norm_num only [Nat.cast_ofNat]
  linarith

/-- The written full-reference compression estimate is sqrt(p)+p.
Its numerical allowance is earned here; the trace-norm proof is not
silently inferred from this scalar calculation. -/
theorem compression_error_allowance (p : ℝ) (hp : 0 ≤ p)
    (ht : p ≤ (201 / 13107200 : ℝ)) :
    Real.sqrt p + p < (1 / 250 : ℝ) := by
  have hs : p < (1 / 255 : ℝ) ^ 2 := lt_of_le_of_lt ht (by norm_num)
  have hr : Real.sqrt p < (1 / 255 : ℝ) := by
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have hp' : p < (1 / 64000 : ℝ) := lt_of_le_of_lt ht (by norm_num)
  calc
    Real.sqrt p + p < (1 / 255 : ℝ) + 1 / 64000 := add_lt_add hr hp'
    _ < (1 / 250 : ℝ) := by norm_num

/-- Source margin with separate occupation-compression and all remaining
implementation errors. Neither error allowance supplies physical controls. -/
theorem completed_readout_margin (source implemented other : ℝ)
    (hs : (1199 / 1620 : ℝ) < source)
    (ho : other ≤ (9 / 250 : ℝ))
    (hi : source - ((1 / 250 : ℝ) + other) ≤ implemented) :
    (7 / 10 : ℝ) < implemented := by
  linarith

end SixBirdsBH.Closure.Smoothness.OccupationCutoff

#print axioms SixBirdsBH.Closure.Smoothness.OccupationCutoff.source_total_number_bound
#print axioms SixBirdsBH.Closure.Smoothness.OccupationCutoff.occupation_tail_bound
#print axioms SixBirdsBH.Closure.Smoothness.OccupationCutoff.actual_source_cutoff
#print axioms SixBirdsBH.Closure.Smoothness.OccupationCutoff.compression_error_allowance
#print axioms SixBirdsBH.Closure.Smoothness.OccupationCutoff.completed_readout_margin
