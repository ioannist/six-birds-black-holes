import SixBirdsBH.Thermodynamics.Sign.Charged
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Real SixBirdsBH.Thermodynamics.Shells
open Filter
open scoped Topology

namespace SixBirdsBH.Thermodynamics.Sign.Charged

/-- Radii for the plotted area spacing `4 log 2` in the shell example. -/
def shellExampleRadius (j : ℕ) : ℝ := √((log 2 / π) * j)

def shellExampleSecant (Q : ℝ) (j : ℕ) : ℝ :=
  log 2 / (rnMass (shellExampleRadius (j+1)) Q - rnMass (shellExampleRadius j) Q)

private theorem area_ratio_bounds : (0.2206 : ℝ) < log 2 / π ∧ log 2 / π < 0.2207 := by
  constructor
  · apply (lt_div_iff₀ pi_pos).mpr
    nlinarith [log_two_gt_d9,pi_lt_d4]
  · apply (div_lt_iff₀ pi_pos).mpr
    nlinarith [log_two_lt_d9,pi_gt_d4]

private theorem shell_radius_square (j : ℕ) : shellExampleRadius j ^ 2 = (log 2 / π) * j :=
  sq_sqrt (mul_nonneg (by linarith [area_ratio_bounds.1]) (Nat.cast_nonneg _))

private theorem shell_radius_strict : StrictMono shellExampleRadius := by
  intro i j hij
  apply sqrt_lt_sqrt (mul_nonneg (by linarith [area_ratio_bounds.1]) (Nat.cast_nonneg _))
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) (by linarith [area_ratio_bounds.1])

private theorem shell_outer_iff (j : ℕ) : |(3/5:ℝ)| < shellExampleRadius j ↔ 2 ≤ j := by
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3/5), shellExampleRadius, lt_sqrt (by norm_num)]
  constructor
  · intro h
    by_contra hn
    have h' : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ log 2 / π by linarith [area_ratio_bounds.1]),
      area_ratio_bounds.2]
  · intro h
    have h' : (2:ℝ) ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ log 2 / π by linarith [area_ratio_bounds.1]),
      area_ratio_bounds.1]

private theorem shell_radius_bounds (j : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 < u)
    (hlj : l^2 ≤ 0.2206*j) (huj : 0.2207*j ≤ u^2) (hj : 0 < j) :
    l < shellExampleRadius j ∧ shellExampleRadius j < u := by
  have hn : (0:ℝ) < j := by exact_mod_cast hj
  exact ⟨(lt_sqrt hl).mpr (hlj.trans_lt (mul_lt_mul_of_pos_right area_ratio_bounds.1 hn)),
    (sqrt_lt' hu).mpr ((mul_lt_mul_of_pos_right area_ratio_bounds.2 hn).trans_le huj)⟩

private theorem threshold_at_three :
    finiteThreshold (shellExampleRadius 3) (shellExampleRadius 4) (shellExampleRadius 5) < (3/5:ℝ)^2 := by
  obtain ⟨h₃',h₃⟩ := shell_radius_bounds 3 (l := 0.813) (u := 0.814)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h₄',h₄⟩ := shell_radius_bounds 4 (l := 0.939) (u := 0.940)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h₅',h₅⟩ := shell_radius_bounds 5 (l := 1.050) (u := 1.051)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  unfold finiteThreshold
  apply (div_lt_iff₀ (by linarith)).mpr
  have hp := mul_lt_mul (mul_lt_mul h₃ h₄.le (by linarith) (by norm_num)) h₅.le
    (by linarith) (by norm_num : 0 ≤ (0.814:ℝ)*0.940)
  linarith

private theorem threshold_at_four :
    (3/5:ℝ)^2 < finiteThreshold (shellExampleRadius 4) (shellExampleRadius 5) (shellExampleRadius 6) := by
  obtain ⟨h₄',h₄⟩ := shell_radius_bounds 4 (l := 0.939) (u := 0.940)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h₅',h₅⟩ := shell_radius_bounds 5 (l := 1.050) (u := 1.051)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h₆',h₆⟩ := shell_radius_bounds 6 (l := 1.150) (u := 1.151)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  unfold finiteThreshold
  apply (lt_div_iff₀ (by linarith)).mpr
  have hp := mul_lt_mul (mul_lt_mul h₄' h₅'.le (by norm_num) (by linarith : 0 ≤ shellExampleRadius 4))
    h₆'.le (by norm_num) (by positivity)
  linarith

/-- On the exact charged figure grid the outer shells start at index two.
The successive inverse-temperature secants decrease through `4 → 5`
and then increase strictly for the rest of the plotted range. -/
theorem shell_example_charged_secants :
    (∀ j, |(3/5:ℝ)| < shellExampleRadius j ↔ 2 ≤ j) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 →
      (j < 4 → shellExampleSecant (3/5) (j+1) < shellExampleSecant (3/5) j) ∧
      (4 ≤ j → shellExampleSecant (3/5) j < shellExampleSecant (3/5) (j+1))) := by
  refine ⟨shell_outer_iff,?_⟩
  intro j hj _
  have hOuter := (shell_outer_iff j).mpr hj
  have h₀ : 0 < shellExampleRadius j := lt_of_le_of_lt (abs_nonneg _) hOuter
  have h₁ := shell_radius_strict (Nat.lt_succ_self j)
  have h₂ := shell_radius_strict (Nat.lt_succ_self (j+1))
  have hGrid : shellExampleRadius j ^ 2 + shellExampleRadius ((j+1)+1) ^ 2 =
      2 * shellExampleRadius (j+1) ^ 2 := by
    simp only [shell_radius_square,Nat.cast_add,Nat.cast_one]
    ring
  have hSign := finite_beta_sign _ _ _ (3/5) (log 2) h₀ h₁ h₂ hGrid hOuter (by linarith [log_two_gt_d9])
  refine ⟨fun h => hSign.2.2.mpr ?_,fun h => hSign.1.mpr ?_⟩
  · have hj' : j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl
    · have hUpper := (finite_threshold_bounds _ _ _ h₀ h₁ h₂).2
      rw [shell_radius_square] at hUpper
      norm_num at hUpper ⊢
      nlinarith [area_ratio_bounds.2]
    · exact threshold_at_three
  · rcases eq_or_lt_of_le h with rfl | h'
    · exact threshold_at_four
    · have hLower := (finite_threshold_bounds _ _ _ h₀ h₁ h₂).1
      rw [shell_radius_square] at hLower
      have hNat : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
      nlinarith [mul_le_mul_of_nonneg_left hNat (show 0 ≤ log 2 / π by linarith [area_ratio_bounds.1]),
        area_ratio_bounds.1]

theorem shell_example_charged_unique_minimum {j : ℕ} (hj : 2 ≤ j) (h12 : j ≤ 12)
    (hne : j ≠ 4) : shellExampleSecant (3/5) 4 < shellExampleSecant (3/5) j := by
  have h := shell_example_charged_secants.2
  by_cases hlt : j < 4
  · have h₃ := (h 3 (by decide) (by decide)).1 (by decide)
    rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
    · exact lt_trans h₃ ((h 2 (by decide) (by decide)).1 (by decide))
    · exact h₃
  · have hAfter (k : ℕ) : 4 < k → k ≤ 12 →
        shellExampleSecant (3/5) 4 < shellExampleSecant (3/5) k := by
      induction k with
      | zero => omega
      | succ k ih =>
          intro hk hMax
          have hₖ : 4 ≤ k := by omega
          have hStep := (h k (by omega) (by omega)).2 hₖ
          rcases eq_or_lt_of_le hₖ with he | hl
          · simpa only [← he] using hStep
          · exact lt_trans (ih hl (by omega)) hStep
    exact hAfter j (by omega) h12

theorem shell_example_small_charge_rises (j : ℕ) (hj : 1 ≤ j) :
    shellExampleSecant (1/10) j < shellExampleSecant (1/10) (j+1) := by
  have ha := area_ratio_bounds.1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hScale : log 2 / π ≤ (log 2 / π)*j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' (by linarith : 0 ≤ log 2 / π)
  have ho : |(1/10:ℝ)| < shellExampleRadius j := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/10), shellExampleRadius, lt_sqrt (by norm_num)]
    linarith
  have h₀ : 0 < shellExampleRadius j := (abs_nonneg _).trans_lt ho
  have h₁ := shell_radius_strict (Nat.lt_succ_self j)
  have h₂ := shell_radius_strict (Nat.lt_succ_self (j+1))
  have hGrid : shellExampleRadius j ^ 2 + shellExampleRadius ((j+1)+1) ^ 2 =
      2 * shellExampleRadius (j+1) ^ 2 := by
    simp only [shell_radius_square,Nat.cast_add,Nat.cast_one]
    ring
  apply (finite_beta_sign _ _ _ (1/10) (log 2) h₀ h₁ h₂ hGrid ho (by linarith [log_two_gt_d9])).1.mpr
  have hLower := (finite_threshold_bounds _ _ _ h₀ h₁ h₂).1
  rw [shell_radius_square] at hLower
  linarith

/-- Reversing the finite first-law legs gives the charge secant at the old
radius and the radial secant at the new charge, with the same total mass change. -/
theorem shell_charge_first {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) (Q₀ Q₁ : ℝ) :
    rnMass r₁ Q₁ - rnMass r₀ Q₀ =
      (Q₀+Q₁)/(2*r₀)*(Q₁-Q₀) + (r₁-r₀)/2*(1-Q₁^2/(r₀*r₁)) := by
  have hCharge : rnMass r₀ Q₁ - rnMass r₀ Q₀ = (Q₀+Q₁)/(2*r₀)*(Q₁-Q₀) := by
    unfold rnMass
    field_simp [h₀.ne']
    ring
  rw [← hCharge, ← rn_mass_difference r₀ r₁ Q₁ h₀ h₁]
  ring

theorem finite_threshold_merge {α : Type*} {l : Filter α} {r : ℝ} (hr : 0 < r)
    (u v w : α → ℝ) (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 r))
    (hw : Tendsto w l (𝓝 r)) :
    Tendsto (fun t => finiteThreshold (u t) (v t) (w t)) l (𝓝 (r^2/3)) := by
  have hDen : r+r+r ≠ 0 := by positivity
  have h := ((hu.mul hv).mul hw).div ((hu.add hv).add hw) hDen
  have hValue : r*r*r/(r+r+r) = r^2/3 := by
    field_simp
    ring
  rw [hValue] at h
  exact h

#print axioms shell_example_charged_secants
#print axioms shell_example_charged_unique_minimum
#print axioms shell_example_small_charge_rises
#print axioms shell_charge_first
#print axioms finite_threshold_merge

end SixBirdsBH.Thermodynamics.Sign.Charged
