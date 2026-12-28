import SixBirdsBH.Limits.Hiddenness.UniformNearestBins

/-! Specialization of the uniform radius to the exact invariant Haar
mean and the original physical clock, uniformly over every retained suffix. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsBH.Limits.Hiddenness.CriticalReadout
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeWordSource NativeMomentNorms NativeSaturationReturn NativeSaturationTime
open NativeRoundedSaturation NativeNearestGrid NativeMomentPurity
open NativeBinReturn NativeRows CatalogueIidReturn UniformNearestBins

theorem correction {a b d r q : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hD : 2 ≤ a*b) (hd : 0 ≤ d) (hda : d ≤ a) (hdb : d ≤ b*r)
    (hq : 0 < q) (hwidth : 2*(r+1) ≤ q*(a*b)) :
    |d*invariantPurity a b r - (d/a + d/(b*r))| ≤ q := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hr0 : 0 < r := by linarith
  have hden : 0 < a^2*b^2-1 := by nlinarith [sq_nonneg (a*b-2)]
  have hmean := (invariantPurity_excess_bounds a b r ha hb hr (by linarith)).2
  have hsign : d*invariantPurity a b r ≤ d/a + d/(b*r) := by
    rw [← mul_one_div d a, ← mul_one_div d (b*r), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  rw [abs_of_nonpos (sub_nonpos.mpr hsign), neg_sub]
  apply le_of_mul_le_mul_right _ hden
  have he : (d/a + d/(b*r) - d*invariantPurity a b r)*(a^2*b^2-1) =
      d*(a+b/r) - (d/a + d/(b*r)) := by
    unfold invariantPurity
    field_simp
    ring
  rw [he]
  have hr' : b/r ≤ b := div_le_self hb0.le hr
  have h1 : d*(a+b/r) ≤ (r+1)*(a*b) := by
    nlinarith [mul_le_mul_of_nonneg_right hdb ha0.le, mul_le_mul_of_nonneg_right hda hb0.le,
      mul_le_mul_of_nonneg_left hr' hd]
  have h2 : (a*b)^2 ≤ 2*(a^2*b^2-1) := by nlinarith [sq_nonneg (a*b-2)]
  have h3 := mul_le_mul_of_nonneg_left h2 hq.le
  have h4 := mul_le_mul_of_nonneg_right hwidth (mul_nonneg ha0.le hb0.le)
  linarith [show 0 ≤ d/a + d/(b*r) by positivity]

theorem power_center (t u : ℕ) :
    ∃ g, (2:ℝ)^min t u / (2:ℝ)^t + (2:ℝ)^min t u / (2:ℝ)^u = center g := by
  rcases le_total t u with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨k,?_⟩
    rw [min_eq_left h,center,pow_add]
    field_simp
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨k,?_⟩
    rw [min_eq_right h,center,pow_add]
    field_simp
    ring

def Enough (m N : ℕ) (q : ℝ) : Prop := 2*((2:ℝ)^m + 1) ≤ q*(2:ℝ)^N

theorem enough_eventually (m : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ N in atTop, Enough m N q := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [h.eventually (eventually_ge_atTop (2*((2:ℝ)^m+1)/q))] with N hn
  exact (div_le_iff₀' hq).mp hn

theorem centered {m N ell t : ℕ} {q : ℝ} (hq : 0 < q) (hn : 0 < N) (ht : t ≤ N)
    (hr : ell ≤ m) (hw : Enough m N q) :
    ∃ g, |(2:ℝ)^tropicalCeiling N ell t * mean N ell t - center g| ≤ q := by
  obtain ⟨g,hg⟩ := power_center t (N-t+ell)
  rw [pow_add] at hg
  have hab : (2:ℝ)^t * 2^(N-t) = 2^N := by rw [← pow_add, Nat.add_sub_of_le ht]
  refine ⟨g, ?_⟩
  rw [← hg]
  refine correction (a:=(2:ℝ)^t) (b:=(2:ℝ)^(N-t)) (r:=(2:ℝ)^ell)
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num)) ?_ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (min_le_left _ _)) ?_ hq ?_
  · rw [hab]
    exact le_self_pow₀ (by norm_num) hn.ne'
  · rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  · rw [hab]
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr) _) (by norm_num)) hw

variable {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] {n L : ℕ}

theorem actual {j m ell : ℕ} {q : ℝ} (hj : 0 < j) (hq : 0 < q)
    (h : Margin j q) (hr : ell ≤ m) (hw : Enough m (n+1) q)
    (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W)) (c : EvaporationClock (n+1))
    (hne : roundedIndex j hj order x σ c ≠ target j (n+1) ell c.val) :
    binRadius q (n+1) ell c.val ≤
      |nativePrefixPurity (physicalCut order c.val) order x c.val σ - mean (n+1) ell c.val| := by
  by_contra! hsmall
  have ht : c.val ≤ n+1 := by have := c.isLt; omega
  obtain ⟨g,hg⟩ := centered hq (by omega) ht hr hw
  have hbin := same hq h hg hsmall
  have hi : (roundedIndex j hj order x σ c).val =
      nearestGridIndex j (-Real.log (nativePrefixPurity (physicalCut order c.val)
        order x c.val σ) / Real.log 2) := by
    change nearestGridIndex j (nativeEntropy order x σ c.val) = _
    rw [nativeEntropy,nativePrefixRenyiTwo_log]
  apply hne
  apply Fin.ext
  rw [hi,hbin]
  unfold target
  apply Eq.symm
  apply min_eq_left
  rw [← hbin,← hi]
  have := (roundedIndex j hj order x σ c).isLt
  omega

#print axioms correction
#print axioms power_center
#print axioms enough_eventually
#print axioms centered
#print axioms actual
end SixBirdsBH.Limits.Hiddenness.CriticalReadout
