/-
Originally developed for the finite Dyck shell model. The source path below
records provenance. The proof bodies are compiled from the public tree.
Original source: review/exploration/P7_FUSION_THERMO_RETURNS_v02/Normalization.lean
-/
import SixBirdsBH.FusionShell.Branches
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-! Quantitative coefficient for the declared model.

This is a limit of the actual counted Catalan entropy secants divided by the
independently supplied mass. It is not an exact affine finite-area entropy law,
not Hawking normalization, and not a physical C4 or first-law return. In a
growing comparison family the admitted finite carrier and independent level
must grow too; no fixed-level untruncated infinite sequence is assumed.
-/
noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Thermodynamics.FusionShell

theorem catalan_ratio_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ catalanRatio n ∧ catalanRatio n < 4 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  unfold catalanRatio
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith
  · apply (div_lt_iff₀ hd).2
    nlinarith

/-- A source-specific elementary logarithmic error estimate for the ACTUAL
Catalan ratio. No asymptotic entropy formula is an input. -/
theorem catalan_log_gap (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ Real.log 4 - Real.log (catalanRatio n) ∧
      Real.log 4 - Real.log (catalanRatio n) ≤ 3 / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  have hb := catalan_ratio_bounds n hn
  have hr : 0 < catalanRatio n := lt_of_lt_of_le (by norm_num) hb.1
  have he : (4 : ℝ) / catalanRatio n - 1 = 6 / (4 * (n : ℝ) + 2) := by
    unfold catalanRatio
    have h0 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h0, h1] <;> ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hr)
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hr.ne', he] at hlog
  have hdiv : (6 : ℝ) / (4 * (n : ℝ) + 2) ≤ 3 / (n : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) + 2) hn0).2
    nlinarith
  exact ⟨sub_nonneg.mpr (Real.log_le_log hr hb.2.le), hlog.trans hdiv⟩

theorem one_plus_sqrt_bounds (x : ℝ) (hx : 0 ≤ x) :
    2 ≤ Real.sqrt (1 + x) + 1 ∧ Real.sqrt (1 + x) + 1 ≤ 2 + x := by
  have hlow : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
  have hhigh : Real.sqrt (1 + x) ≤ 1 + x := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ 1 + x)).2
    nlinarith [sq_nonneg x]
  exact ⟨by linarith, by linarith⟩

theorem normalized_sqrt_ratio (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) =
      Real.sqrt (1 + 1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn')
  rw [← Real.sqrt_div (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)]
  congr 1
  push_cast
  field_simp [hn0] <;> ring

/-- Exact identity for beta/mass, derived from Sign.beta_closed_form and
Carrier.mass. The coefficient has not been inserted as a model premise. -/
theorem beta_over_mass_exact (mu : ℝ) (hmu : 0 < mu) (n : ℕ) (hn : 1 ≤ n) :
    beta mu n / mass mu n =
      ((Real.sqrt (1 + 1 / (n : ℝ)) + 1) / mu ^ 2) * Real.log (catalanRatio n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hn'))
  rw [beta_closed_form mu hmu n]
  unfold mass
  calc
    _ = ((Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) + 1) / mu ^ 2) *
        Real.log (catalanRatio n) := by
          field_simp [hmu.ne', hs] <;> ring
    _ = _ := by rw [normalized_sqrt_ratio n hn]

/-- A direct O(1/n) numerator bound; in particular there is no uncontrolled
passage from a Stirling remainder to differentiated finite shell counts. -/
theorem normalized_numerator_error (n : ℕ) (hn : 1 ≤ n) :
    |(Real.sqrt (1 + 1 / (n : ℝ)) + 1) * Real.log (catalanRatio n) -
        2 * Real.log 4| ≤ (Real.log 4 + 6) / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  have hg := catalan_log_gap n hn
  have hs := one_plus_sqrt_bounds (1 / (n : ℝ)) (by positivity)
  have hr : 0 ≤ Real.log (catalanRatio n) := (Real.log_pos (catalan_ratio_one_lt n hn)).le
  have hl : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have hu : (Real.sqrt (1 + 1 / (n : ℝ)) + 1) * Real.log (catalanRatio n) -
      2 * Real.log 4 ≤ Real.log 4 / (n : ℝ) := by
    have hfirst := mul_le_mul_of_nonneg_right hs.2 hr
    have hsecond := mul_le_mul_of_nonneg_left (sub_nonneg.mp hg.1)
      (show (0 : ℝ) ≤ 2 + 1 / (n : ℝ) by positivity)
    calc
      _ ≤ (2 + 1 / (n : ℝ)) * Real.log 4 - 2 * Real.log 4 :=
        sub_le_sub_right (hfirst.trans hsecond) _
      _ = _ := by ring
  have hlower : -(6 / (n : ℝ)) ≤
      (Real.sqrt (1 + 1 / (n : ℝ)) + 1) * Real.log (catalanRatio n) -
        2 * Real.log 4 := by
    have hprod := mul_le_mul_of_nonneg_right hs.1 hr
    have hgap2 : 2 * (Real.log 4 - Real.log (catalanRatio n)) ≤ 6 / (n : ℝ) := by
      calc
        _ ≤ 2 * (3 / (n : ℝ)) := mul_le_mul_of_nonneg_left hg.2 (by norm_num)
        _ = _ := by ring
    linarith
  have hsplit : (Real.log 4 + 6) / (n : ℝ) =
      Real.log 4 / (n : ℝ) + 6 / (n : ℝ) := by ring
  have hlogdiv : 0 ≤ Real.log 4 / (n : ℝ) := div_nonneg hl hn0.le
  have hconstdiv : (0 : ℝ) ≤ 6 / (n : ℝ) := by positivity
  apply abs_le.mpr
  constructor <;> rw [hsplit] <;> linarith

theorem beta_over_mass_error (mu : ℝ) (hmu : 0 < mu) (n : ℕ) (hn : 1 ≤ n) :
    |beta mu n / mass mu n - 2 * Real.log 4 / mu ^ 2| ≤
      ((Real.log 4 + 6) / mu ^ 2) / (n : ℝ) := by
  rw [beta_over_mass_exact mu hmu n hn]
  have hform :
      ((Real.sqrt (1 + 1 / (n : ℝ)) + 1) / mu ^ 2) * Real.log (catalanRatio n) -
        2 * Real.log 4 / mu ^ 2 =
      ((Real.sqrt (1 + 1 / (n : ℝ)) + 1) * Real.log (catalanRatio n) -
        2 * Real.log 4) / mu ^ 2 := by ring
  rw [hform, abs_div, abs_of_pos (pow_pos hmu 2)]
  calc
    _ ≤ ((Real.log 4 + 6) / (n : ℝ)) / mu ^ 2 :=
      div_le_div_of_nonneg_right (normalized_numerator_error n hn) (sq_nonneg mu)
    _ = _ := by ring

theorem beta_over_mass_tendsto (mu : ℝ) (hmu : 0 < mu) :
    Tendsto (fun n : ℕ => beta mu n / mass mu n) atTop
      (𝓝 (2 * Real.log 4 / mu ^ 2)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖beta mu n / mass mu n - 2 * Real.log 4 / mu ^ 2‖ ≤
        ((Real.log 4 + 6) / mu ^ 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Real.norm_eq_abs] using beta_over_mass_error mu hmu n hn
  have hz : Tendsto (fun n : ℕ => beta mu n / mass mu n - 2 * Real.log 4 / mu ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero_norm' hbound
      (tendsto_const_div_atTop_nhds_zero_nat ((Real.log 4 + 6) / mu ^ 2))
  have hadd := hz.add (tendsto_const_nhds (x := 2 * Real.log 4 / mu ^ 2))
  have hfun :
      (fun n : ℕ => beta mu n / mass mu n - 2 * Real.log 4 / mu ^ 2 +
        2 * Real.log 4 / mu ^ 2) = (fun n : ℕ => beta mu n / mass mu n) := by
    funext n
    ring
  change Tendsto (fun n : ℕ => beta mu n / mass mu n - 2 * Real.log 4 / mu ^ 2 +
    2 * Real.log 4 / mu ^ 2) atTop (𝓝 (0 + 2 * Real.log 4 / mu ^ 2)) at hadd
  rw [hfun, zero_add] at hadd
  exact hadd

theorem reference_entropy_cancels (reference mu : ℝ) (n : ℕ) :
    ((entropy (n + 1) + reference) - (entropy n + reference)) /
      (mass mu (n + 1) - mass mu n) = beta mu n := by
  unfold beta
  congr 1
  ring

theorem actual_code_normalized_return (K : ℕ) (i j : Index K)
    (hji : j.val = i.val + 1) (mu : ℝ) :
    ((shellEntropy K j - shellEntropy K i) / (mass mu j.val - mass mu i.val)) /
      mass mu i.val = beta mu i.val / mass mu i.val := by
  rw [actual_code_secant K i j hji mu]

/-- A sufficient admission statement for every path used in a growing
comparison. K and L are allowed to grow; this is not a fixed-level limit. -/
theorem growing_level_admission (K L : ℕ → ℕ)
    (hK : ∀ n, n + 2 ≤ K n) (hL : ∀ n, K n ≤ L n)
    (n j : ℕ) (hj : j ≤ n + 2) (p : Fiber j) (time : ℕ) :
    height p.val time ≤ L n :=
  fiber_height_le_level (hj.trans ((hK n).trans (hL n))) p time

theorem no_fixed_level_for_admission (L : ℕ) : ¬∀ n : ℕ, n + 2 ≤ L := by
  intro h
  have hn := h L
  omega

end SixBirdsBH.Thermodynamics.FusionShell

#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_ratio_bounds
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_log_gap
#print axioms SixBirdsBH.Thermodynamics.FusionShell.one_plus_sqrt_bounds
#print axioms SixBirdsBH.Thermodynamics.FusionShell.normalized_sqrt_ratio
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_over_mass_exact
#print axioms SixBirdsBH.Thermodynamics.FusionShell.normalized_numerator_error
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_over_mass_error
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_over_mass_tendsto
#print axioms SixBirdsBH.Thermodynamics.FusionShell.reference_entropy_cancels
#print axioms SixBirdsBH.Thermodynamics.FusionShell.actual_code_normalized_return
#print axioms SixBirdsBH.Thermodynamics.FusionShell.growing_level_admission
#print axioms SixBirdsBH.Thermodynamics.FusionShell.no_fixed_level_for_admission
