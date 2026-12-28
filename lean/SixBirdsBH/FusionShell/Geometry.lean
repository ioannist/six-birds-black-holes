/-
Originally developed for the finite Dyck shell model. The source path below
records provenance. The proof bodies are compiled from the public tree.
Original source: review/exploration/P7_FUSION_THERMO_RETURNS_v02/Geometry.lean
-/
import SixBirdsBH.FusionShell.Branches

/-! Explicit finite geometric budget and finite normalization
boundary for the declared Dyck/T1 model. Geometry is a central observable,
separate from log-fiber entropy. No C4 identification is assumed or concluded.
The strict second difference prevents an EXACT affine area law on three
adjacent positive-branch shells; it does not obstruct an asymptotic coefficient.
-/
noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Thermodynamics.FusionShell
open SixBirdsQGGR SixBirdsBH.Horizon

theorem geometric_area_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ geometricArea a n := mul_nonneg ha (Nat.cast_nonneg n)

theorem finite_geometric_area_budget (a : ℝ) (ha : 0 ≤ a) (K : ℕ) (i : Index K) :
    geometricArea a i.val ≤ a * (K : ℝ) := by
  unfold geometricArea
  apply mul_le_mul_of_nonneg_left _ ha
  exact_mod_cast (Nat.le_of_lt_succ i.isLt)

def geometricAreaOperator (a : ℝ) (K : ℕ) : CMatrix (State K) (State K) :=
  sectorDiagonal (sector K) (fun i => (geometricArea a i.val : ℂ))

theorem geometric_area_exterior_return (a : ℝ) (K : ℕ) :
    (encoding K)ᴴ * ((1 : CMatrix (State K) (State K)) ⊗ₖ
      Matrix.diagonal (fun i : Index K => (geometricArea a i.val : ℂ))) * encoding K =
      geometricAreaOperator a K :=
  sector_center_exposed (sector K) _

theorem entropy_increment_strict (n : ℕ) (hn : 1 ≤ n) :
    entropy (n + 1) - entropy n < entropy (n + 2) - entropy (n + 1) := by
  have hl := Real.log_lt_log
    (lt_trans zero_lt_one (catalan_ratio_one_lt n hn)) (catalan_ratio_step_strict n)
  rw [← entropy_increment n, ← entropy_increment (n + 1)] at hl
  simpa only [Nat.add_assoc] using hl

theorem entropy_second_difference_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < entropy (n + 2) - 2 * entropy (n + 1) + entropy n := by
  have h := entropy_increment_strict n hn
  linarith

def entropyAreaResidual (a coefficient reference : ℝ) (n : ℕ) : ℝ :=
  entropy n - (coefficient * geometricArea a n + reference)

theorem area_residual_second_difference (a coefficient reference : ℝ) (n : ℕ) :
    entropyAreaResidual a coefficient reference (n + 2) -
        2 * entropyAreaResidual a coefficient reference (n + 1) +
          entropyAreaResidual a coefficient reference n =
      entropy (n + 2) - 2 * entropy (n + 1) + entropy n := by
  unfold entropyAreaResidual geometricArea
  push_cast
  ring

/-- A certified finite error is necessary even after choosing a reference
entropy. This bound does not assert any asymptotic or physical error rate. -/
theorem finite_area_law_error_lower_bound (a coefficient reference error : ℝ)
    (n : ℕ)
    (h0 : |entropyAreaResidual a coefficient reference n| ≤ error)
    (h1 : |entropyAreaResidual a coefficient reference (n + 1)| ≤ error)
    (h2 : |entropyAreaResidual a coefficient reference (n + 2)| ≤ error) :
    (entropy (n + 2) - 2 * entropy (n + 1) + entropy n) / 4 ≤ error := by
  have hr := area_residual_second_difference a coefficient reference n
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  linarith

theorem no_exact_affine_area_on_three_shells (a coefficient reference : ℝ)
    (n : ℕ) (hn : 1 ≤ n) :
    ¬ (entropy n = coefficient * geometricArea a n + reference ∧
       entropy (n + 1) = coefficient * geometricArea a (n + 1) + reference ∧
       entropy (n + 2) = coefficient * geometricArea a (n + 2) + reference) := by
  rintro ⟨h0, h1, h2⟩
  have hr := area_residual_second_difference a coefficient reference n
  have hp := entropy_second_difference_pos n hn
  simp only [entropyAreaResidual, h0, h1, h2, sub_self, mul_zero, sub_zero, zero_add] at hr
  linarith

end SixBirdsBH.Thermodynamics.FusionShell

#print axioms SixBirdsBH.Thermodynamics.FusionShell.finite_geometric_area_budget
#print axioms SixBirdsBH.Thermodynamics.FusionShell.geometric_area_exterior_return
#print axioms SixBirdsBH.Thermodynamics.FusionShell.entropy_increment_strict
#print axioms SixBirdsBH.Thermodynamics.FusionShell.entropy_second_difference_pos
#print axioms SixBirdsBH.Thermodynamics.FusionShell.area_residual_second_difference
#print axioms SixBirdsBH.Thermodynamics.FusionShell.finite_area_law_error_lower_bound
#print axioms SixBirdsBH.Thermodynamics.FusionShell.no_exact_affine_area_on_three_shells
