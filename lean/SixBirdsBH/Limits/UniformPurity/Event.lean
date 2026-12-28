import SixBirdsBH.Limits.UniformPurity.Primary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Pending focused receipt. Actual original Rényi-2 entropy gap -> purity
excess event, with positivity and the source ceiling earned from original APIs. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

def originalPurityAt (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : Fin (n+2)) : ℝ :=
  purity (S.atCut ρ t.val).marginalRight

def originalExcess (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : Fin (n+2)) : ℝ :=
  (2 : ℝ)^(min t.val (n+1-t.val+Fintype.card E))*originalPurityAt S ρ t-1

theorem original_entropy_purity (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : Fin (n+2)) : S.entropy ρ t.val= -Real.log (originalPurityAt S ρ t)/Real.log 2 := by
  rw [S.entropy_of_le ρ t.val (by have := t.isLt; omega),renyiTwoBits_eq_purity]
  rfl

/-- Valid for ANY real gap level, including0. It uses the ACTUAL source
entropy definition, not a supplied relationship between an event and excess. -/
theorem entropy_gap_excess (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : Fin (n+2)) (T : ℕ) (L : ℝ) (hgap:L≤(T : ℝ)-S.entropy ρ t.val) :
    Real.exp (L*Real.log 2)-1≤(2 : ℝ)^T*originalPurityAt S ρ t-1 := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0<originalPurityAt S ρ t := purity_pos _
  rw [original_entropy_purity] at hgap
  simp only [neg_div] at hgap
  have hquot : L-(T : ℝ)≤Real.log (originalPurityAt S ρ t)/Real.log 2 := by linarith
  have hprod := (le_div_iff₀ hlog2).mp hquot
  have hlog : L*Real.log 2≤Real.log ((2 : ℝ)^T*originalPurityAt S ρ t) := by
    rw [Real.log_mul (pow_ne_zero T (by norm_num : (2 : ℝ)≠0)) (ne_of_gt hp),Real.log_pow]
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (mul_pos (pow_pos (by norm_num) T) hp)] at hexp
  linarith

/-- Actual source purity and untouched-environment dimension pay every
nonnegative excess required by finite Markov, for the ORIGINAL schedule. -/
theorem original_excess_nonneg (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (t : Fin (n+2)) : 0≤originalExcess S ρ t := by
  have hceil := original_pure_entropy_ceiling S ρ hρ t
  have h := entropy_gap_excess S ρ t (min t.val (n+1-t.val+Fintype.card E)) 0 (by linarith)
  norm_num only [zero_mul,Real.exp_zero,sub_self] at h
  exact h

theorem profile_threshold_positive (L : ℝ) (hL:0<L) : 0<Real.exp (L*Real.log 2)-1 := by
  apply sub_pos.mpr
  apply Real.one_lt_exp_iff.mpr
  exact mul_pos hL (Real.log_pos (by norm_num))

theorem profile_threshold_rpow (L : ℝ) : Real.exp (L*Real.log 2)-1=Real.rpow 2 L-1 := by
  have h := Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2) L
  change Real.rpow 2 L=Real.exp (Real.log 2*L) at h
  rw [h,mul_comm L]

#print axioms original_entropy_purity
#print axioms entropy_gap_excess
#print axioms original_excess_nonneg
#print axioms profile_threshold_positive
#print axioms profile_threshold_rpow
end SixBirdsBH.Limits.UniformPurity
