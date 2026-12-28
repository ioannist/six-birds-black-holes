import SixBirdsBH.Thermodynamics.Shells
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-! Neutral sign and quantitative return from the actual shell quotient.

Entropy and geometric mass are the accepted original shell readouts. The
inverse temperature below is their actual fixed-charge directional quotient,
not a new prescribed beta profile. All results retain arbitrary positive area
spacing a. Whole physical neutral (M,Q) shells use C=0: otherwise zero charge
spacing has duplicate charge slots and the label-conditioned shell is finer.

The polynomial continuum extension is proved to match the source values and
its derivative is compared quantitatively to the original finite quotient.
No absolute Hawking coefficient, work law, emission or evaporation is claimed.
Source only; root owns compiler checks and routine repairs.
-/
noncomputable section
open Filter Topology

namespace SixBirdsBH.Thermodynamics.Sign
open Shells

variable {K C : ℕ}

theorem neutral_mass_difference (a : ℝ) (i : Fin K) (q : Fin (C+1)) :
    massDifference a 0 i q =
      (radius a (i.succ,q) - radius a (i.castSucc,q)) / 2 := by
  rw [massDifference, mass_neutral, mass_neutral]
  ring

theorem neutral_mass_difference_positive (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) : 0 < massDifference a 0 i q := by
  rw [neutral_mass_difference]
  exact div_pos (sub_pos.mpr (radius_step_pos a ha i q)) (by norm_num)

theorem neutral_mass_step_strict (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    mass a 0 (i.castSucc,q) < mass a 0 (i.succ,q) := by
  exact sub_pos.mp (neutral_mass_difference_positive a ha i q)

/-- Exact rationalization of the ORIGINAL entropy/mass finite difference. -/
theorem neutral_beta_exact (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    directionalInverseTemperature a 0 i q =
      (8 * Real.pi * Real.log 2 / a) *
        (radius a (i.castSucc,q) + radius a (i.succ,q)) := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have h1 := radius_pos a ha (i.succ,q)
  have hs : radius a (i.succ,q) + radius a (i.castSucc,q) ≠ 0 := by positivity
  rw [directionalInverseTemperature, entropy_difference_log_two,
    neutral_mass_difference, radius_step_exact a ha i q]
  field_simp [ne_of_gt ha, ne_of_gt Real.pi_pos, hs]
  <;> ring

theorem neutral_beta_positive (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    0 < directionalInverseTemperature a 0 i q := by
  unfold directionalInverseTemperature
  rw [entropy_difference_log_two]
  exact div_pos (Real.log_pos (by norm_num))
    (neutral_mass_difference_positive a ha i q)

/-- Two consecutive genuine edges of a single shell family. The shared
middle shell is derived from the Fin embeddings, not duplicated as a profile. -/
theorem neutral_beta_step_strict (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    directionalInverseTemperature (K:=K+1) a 0 i.castSucc q <
      directionalInverseTemperature (K:=K+1) a 0 i.succ q := by
  have h0 := radius_step_pos a ha i.castSucc q
  have h1 := radius_step_pos a ha i.succ q
  have hmid : (i.castSucc.succ : Fin (K+2)) = i.succ.castSucc := by
    apply Fin.ext
    simp
  rw [hmid] at h0
  rw [neutral_beta_exact a ha i.castSucc q, neutral_beta_exact a ha i.succ q]
  rw [hmid]
  have hc : 0 < 8 * Real.pi * Real.log 2 / a :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (Real.log_pos (by norm_num))) ha
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- No duplicate neutral charge slots: the entropy is the full physical
joint-(M,Q) fiber count at fixed exterior preparation. -/
theorem neutral_whole_shell_entropy (a : ℝ) (ha : 0 < a) (s : Sector K 0) :
    Real.log (Fintype.card (JointFiber a 0 s)) = entropy s := by
  have hb : |(0 : ℝ)| * ((0 : ℕ) : ℝ) < Real.sqrt (a / (4 * Real.pi)) := by
    simpa using Real.sqrt_pos.2 (div_pos ha (by positivity : 0 < 4 * Real.pi))
  rw [joint_fiber_card a 0 ha (Or.inr rfl) hb s, entropy, interior_card]

def neutralEntropyExtension (a M : ℝ) : ℝ :=
  (16 * Real.pi * Real.log 2 / a) * M ^ 2

def neutralBetaLimit (a M : ℝ) : ℝ := (32 * Real.pi * Real.log 2 / a) * M

/-- The extension interpolates the ACTUAL shell entropy at every actual
neutral source mass; matching is earned by the independent geometric identity. -/
theorem neutral_entropy_extension_matches (a : ℝ) (ha : 0 < a) (s : Sector K C) :
    neutralEntropyExtension a (mass a 0 s) = entropy s := by
  have hg := neutral_area_mass_square a ha s
  have he := entropy_area_scaled a s
  unfold neutralEntropyExtension
  apply (mul_right_cancel₀ (ne_of_gt ha))
  field_simp [ne_of_gt ha]
  nlinarith [congrArg (fun x : ℝ => Real.log 2 * x) hg]

theorem neutral_entropy_extension_hasDerivAt (a M : ℝ) :
    HasDerivAt (neutralEntropyExtension a) (neutralBetaLimit a M) M := by
  convert (hasDerivAt_pow 2 M).const_mul (16 * Real.pi * Real.log 2 / a) using 1 <;>
    simp only [neutralEntropyExtension, neutralBetaLimit, pow_one] <;> ring

theorem neutral_beta_limit_positive (a : ℝ) (ha : 0 < a) (M : ℝ) (hM : 0 < M) :
    0 < neutralBetaLimit a M := by
  unfold neutralBetaLimit
  exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.log_pos (by norm_num))) ha) hM

theorem neutral_beta_limit_hasDerivAt (a M : ℝ) :
    HasDerivAt (neutralBetaLimit a) (32 * Real.pi * Real.log 2 / a) M :=
  hasDerivAt_const_mul _

theorem neutral_beta_limit_slope_positive (a : ℝ) (ha : 0 < a) :
    0 < 32 * Real.pi * Real.log 2 / a :=
  div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.log_pos (by norm_num))) ha

def neutralRelativeError (a : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  directionalInverseTemperature a 0 i q /
    neutralBetaLimit a (mass a 0 (i.castSucc,q)) - 1

theorem neutral_relative_error_exact (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    neutralRelativeError a i q =
      (radius a (i.succ,q) - radius a (i.castSucc,q)) /
        (2 * radius a (i.castSucc,q)) := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [neutralRelativeError, neutral_beta_exact a ha i q, neutralBetaLimit, mass_neutral]
  field_simp [ne_of_gt ha, ne_of_gt Real.pi_pos, hl, ne_of_gt h0]
  <;> ring

theorem neutral_relative_error_positive (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) : 0 < neutralRelativeError a i q := by
  rw [neutral_relative_error_exact a ha i q]
  exact div_pos (sub_pos.mpr (radius_step_pos a ha i q))
    (mul_pos (by norm_num) (radius_pos a ha _))

/-- Quantitative original finite-to-continuum return at the lower source
mass. The error is relative because both sampled betas grow with shell index. -/
theorem neutral_relative_error_bound (a : ℝ) (ha : 0 < a)
    (i : Fin K) (q : Fin (C+1)) :
    neutralRelativeError a i q ≤ 1 / (4 * (quanta (i.castSucc,q) : ℝ)) := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have h01 := radius_step_pos a ha i q
  have hn : 0 < (quanta (i.castSucc,q) : ℝ) := by
    exact_mod_cast quanta_positive (i.castSucc,q)
  have hgeom : 4 * Real.pi * (radius a (i.castSucc,q)) ^ 2 =
      a * (quanta (i.castSucc,q) : ℝ) := by
    have hh := sphere_area_return a ha (i.castSucc,q)
    simpa only [area] using hh.symm
  have hd : radius a (i.succ,q) - radius a (i.castSucc,q) ≤
      a / (8 * Real.pi * radius a (i.castSucc,q)) := by
    rw [radius_step_exact a ha i q]
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    nlinarith [Real.pi_pos]
  have he : (a / (8 * Real.pi * radius a (i.castSucc,q))) /
      (2 * radius a (i.castSucc,q)) =
        1 / (4 * (quanta (i.castSucc,q) : ℝ)) := by
    field_simp [ne_of_gt h0, ne_of_gt Real.pi_pos, ne_of_gt hn]
    nlinarith [hgeom]
  rw [neutral_relative_error_exact a ha i q]
  exact (div_le_div_of_nonneg_right hd (by positivity)).trans_eq he

/-- Last edge of the actual neutral C=0 family with bound j+1. Its lower
shell has j+1 interior qubits; no new entropy or mass path is introduced. -/
def neutralSequenceError (a : ℝ) (j : ℕ) : ℝ :=
  neutralRelativeError (K:=j+1) (C:=0) a ⟨j,by omega⟩ 0

theorem neutral_sequence_error_bound (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ neutralSequenceError a j ∧
      neutralSequenceError a j ≤ 1 / (4 * ((j : ℝ) + 1)) := by
  constructor
  · exact (neutral_relative_error_positive a ha (⟨j,by omega⟩ : Fin (j+1)) (0 : Fin 1)).le
  · simpa only [neutralSequenceError, quanta, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one] using
      neutral_relative_error_bound a ha (⟨j,by omega⟩ : Fin (j+1)) (0 : Fin 1)

theorem neutral_sequence_error_tendsto_zero (a : ℝ) (ha : 0 < a) :
    Tendsto (neutralSequenceError a) atTop (𝓝 0) := by
  have hb : Tendsto (fun j : ℕ => 1 / (4 * ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have he : (fun j : ℕ => 1 / (4 * ((j : ℝ) + 1))) =
        (fun j : ℕ => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1))) := by
      funext j
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj]
    rw [he]
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1 / 4 : ℝ)
  exact squeeze_zero (fun j => (neutral_sequence_error_bound a ha j).1)
    (fun j => (neutral_sequence_error_bound a ha j).2) hb

#print axioms neutral_mass_difference
#print axioms neutral_mass_difference_positive
#print axioms neutral_mass_step_strict
#print axioms neutral_beta_exact
#print axioms neutral_beta_positive
#print axioms neutral_beta_step_strict
#print axioms neutral_whole_shell_entropy
#print axioms neutralEntropyExtension
#print axioms neutralBetaLimit
#print axioms neutral_entropy_extension_matches
#print axioms neutral_entropy_extension_hasDerivAt
#print axioms neutral_beta_limit_positive
#print axioms neutral_beta_limit_hasDerivAt
#print axioms neutral_beta_limit_slope_positive
#print axioms neutralRelativeError
#print axioms neutral_relative_error_exact
#print axioms neutral_relative_error_positive
#print axioms neutral_relative_error_bound
#print axioms neutralSequenceError
#print axioms neutral_sequence_error_bound
#print axioms neutral_sequence_error_tendsto_zero

end SixBirdsBH.Thermodynamics.Sign
