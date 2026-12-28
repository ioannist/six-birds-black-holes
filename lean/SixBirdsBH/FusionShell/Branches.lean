/-
Originally developed for the finite Dyck shell model. The source path below
records provenance. The proof bodies are compiled from the public tree.
Original source: review/exploration/P7_FUSION_SHELL_MODEL_v02/Sign.lean
-/
import SixBirdsBH.FusionShell.Shells
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Exact finite fusion-shell model sign.

The entropy below is the logarithm of Carrier's actual Dyck-word fiber card.
The positive mass scale is supplied independently of that count. No Hawking
coefficient, desired sign, successful thermodynamic return or physical-state
recognition is a structure field or hypothesis. The branch starts at n = 1;
n = 0 is retained as an explicit zero-secant control.

These varying-puncture-number model secants are not the fixed-N partial
temperature of the Ghosh--Perez ensemble. No physical black-hole entropy,
absolute area-law coefficient, charged first law or evaporation is concluded.
-/
noncomputable section

namespace SixBirdsBH.Thermodynamics.FusionShell

theorem catalan_count_pos (n : ℕ) : 0 < catalan n := catalan_positive n

theorem fiber_card_pos (n : ℕ) : 0 < Fintype.card (Fiber n) := by
  rw [fiber_card]
  exact catalan_count_pos n

/-- Reuse the existing exact Catalan/central-binomial count; no new
enumeration or asymptotic approximation supplies this recurrence. -/
theorem catalan_count_recurrence (n : ℕ) :
    (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
  have hnext : (n + 2) * catalan (n + 1) = (n + 1).centralBinom := by
    simpa [Nat.add_assoc] using succ_mul_catalan_eq_centralBinom (n + 1)
  have hmul :
      (n + 1) * ((n + 2) * catalan (n + 1)) =
        (n + 1) * ((4 * n + 2) * catalan n) := by
    rw [hnext, Nat.succ_mul_centralBinom_succ,
      ← succ_mul_catalan_eq_centralBinom n]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

def catalanRatio (n : ℕ) : ℝ := (4 * (n : ℝ) + 2) / ((n : ℝ) + 2)

theorem catalan_ratio_from_count (n : ℕ) :
    (catalan (n + 1) : ℝ) / (catalan n : ℝ) = catalanRatio n := by
  have hc : (catalan n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (catalan_count_pos n))
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold catalanRatio
  apply (div_eq_div_iff hc hd).2
  have h : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
      (4 * (n : ℝ) + 2) * (catalan n : ℝ) := by
    exact_mod_cast catalan_count_recurrence n
  calc
    _ = ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) := mul_comm _ _
    _ = _ := h

theorem catalan_ratio_one_lt (n : ℕ) (hn : 1 ≤ n) : 1 < catalanRatio n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold catalanRatio
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2
  nlinarith

theorem catalan_ratio_step_strict (n : ℕ) : catalanRatio n < catalanRatio (n + 1) := by
  unfold catalanRatio
  apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2)).2
  push_cast
  nlinarith

theorem entropy_increment (n : ℕ) :
    entropy (n + 1) - entropy n = Real.log (catalanRatio n) := by
  have hc0 : (catalan n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (catalan_count_pos n))
  have hc1 : (catalan (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (catalan_count_pos (n + 1)))
  rw [entropy_count (n + 1), entropy_count n, ← Real.log_div hc1 hc0,
    catalan_ratio_from_count]

theorem sqrt_step_strict (n : ℕ) :
    Real.sqrt (n : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  exact_mod_cast Nat.lt_succ_self n

theorem sqrt_gap_pos (n : ℕ) :
    0 < Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) :=
  sub_pos.mpr (sqrt_step_strict n)

theorem sqrt_gap_product (n : ℕ) :
    (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
      (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
  have h0 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)
  push_cast at h1 ⊢
  nlinarith

theorem mass_gap (mu : ℝ) (n : ℕ) :
    mass mu (n + 1) - mass mu n =
      mu * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
  unfold mass
  ring

theorem mass_gap_pos (mu : ℝ) (hmu : 0 < mu) (n : ℕ) :
    0 < mass mu (n + 1) - mass mu n := by
  rw [mass_gap]
  exact mul_pos hmu (sqrt_gap_pos n)

/-- This closed form is derived from the actual fiber entropy and actual
supplied mass differences, not installed as a new definition of beta. -/
theorem beta_closed_form (mu : ℝ) (hmu : 0 < mu) (n : ℕ) :
    beta mu n =
      ((Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) / mu) *
        Real.log (catalanRatio n) := by
  have hg : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) ≠ 0 :=
    ne_of_gt (sqrt_gap_pos n)
  have hm : mu ≠ 0 := ne_of_gt hmu
  have hinv : (1 : ℝ) /
      (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by
    apply (div_eq_iff hg).2
    nlinarith [sqrt_gap_product n]
  unfold beta
  rw [entropy_increment, mass_gap]
  calc
    _ = ((1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))) / mu) *
        Real.log (catalanRatio n) := by
          field_simp [hm, hg] <;> ring
    _ = _ := by rw [hinv]

theorem beta_prefactor_pos (mu : ℝ) (hmu : 0 < mu) (n : ℕ) :
    0 < (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) / mu := by
  have hp : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)) hmu

theorem beta_prefactor_step_strict (mu : ℝ) (hmu : 0 < mu) (n : ℕ) :
    (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) / mu <
      (Real.sqrt ((n + 1 + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)) / mu := by
  exact div_lt_div_of_pos_right
    (add_lt_add (sqrt_step_strict (n + 1)) (sqrt_step_strict n)) hmu

theorem beta_pos (mu : ℝ) (hmu : 0 < mu) (n : ℕ) (hn : 1 ≤ n) :
    0 < beta mu n := by
  rw [beta_closed_form mu hmu n]
  exact mul_pos (beta_prefactor_pos mu hmu n)
    (Real.log_pos (catalan_ratio_one_lt n hn))

theorem beta_step_strict (mu : ℝ) (hmu : 0 < mu) (n : ℕ) (hn : 1 ≤ n) :
    beta mu n < beta mu (n + 1) := by
  have hlog : 0 < Real.log (catalanRatio n) :=
    Real.log_pos (catalan_ratio_one_lt n hn)
  have hlogstep : Real.log (catalanRatio n) < Real.log (catalanRatio (n + 1)) :=
    Real.log_lt_log (lt_trans zero_lt_one (catalan_ratio_one_lt n hn))
      (catalan_ratio_step_strict n)
  rw [beta_closed_form mu hmu n, beta_closed_form mu hmu (n + 1)]
  calc
    _ < ((Real.sqrt ((n + 1 + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)) / mu) *
        Real.log (catalanRatio n) :=
      mul_lt_mul_of_pos_right (beta_prefactor_step_strict mu hmu n) hlog
    _ < _ := mul_lt_mul_of_pos_left hlogstep (beta_prefactor_pos mu hmu (n + 1))

theorem beta_strictMono_shift (mu : ℝ) (hmu : 0 < mu) :
    StrictMono (fun n : ℕ => beta mu (n + 1)) :=
  strictMono_nat_of_lt_succ (fun n => beta_step_strict mu hmu (n + 1) (by omega))

/-- The vacuum-to-first-pair ratio is one, so its secant is zero rather than
being silently included in the positive branch. -/
theorem beta_zero (mu : ℝ) : beta mu 0 = 0 := by
  simp [beta, entropy_count]

/-- Every compared endpoint lies in Carrier's finite State K. K below three
has no such comparison; the theorem does not manufacture nonempty branches. -/
theorem finite_identified_branch (mu : ℝ) (hmu : 0 < mu) (K n : ℕ)
    (hn : 1 ≤ n) (hK : n + 2 ≤ K) :
    0 < beta mu n ∧ beta mu n < beta mu (n + 1) ∧
      n ≤ K ∧ n + 1 ≤ K ∧ n + 2 ≤ K := by
  exact ⟨beta_pos mu hmu n hn, beta_step_strict mu hmu n hn,
    by omega, by omega, hK⟩

/-- Return to the actual finite T1 shell fibers, with all three endpoint
indices in the declared model. This is not merely a sign for abstract numbers. -/
theorem actual_code_positive_increasing (mu : ℝ) (hmu : 0 < mu) (K : ℕ)
    (i j k : Index K) (hji : j.val = i.val + 1) (hkj : k.val = j.val + 1)
    (hi : 1 ≤ i.val) :
    0 < (shellEntropy K j - shellEntropy K i) / (mass mu j.val - mass mu i.val) ∧
      (shellEntropy K j - shellEntropy K i) / (mass mu j.val - mass mu i.val) <
        (shellEntropy K k - shellEntropy K j) / (mass mu k.val - mass mu j.val) := by
  rw [actual_code_secant K i j hji mu, actual_code_secant K j k hkj mu]
  refine ⟨beta_pos mu hmu i.val hi, ?_⟩
  rw [hji]
  exact beta_step_strict mu hmu i.val hi

theorem no_positive_comparison_below_three (K : ℕ) (hK : K < 3) :
    ¬∃ n : ℕ, 1 ≤ n ∧ n + 2 ≤ K := by
  omega

end SixBirdsBH.Thermodynamics.FusionShell

#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_count_pos
#print axioms SixBirdsBH.Thermodynamics.FusionShell.fiber_card_pos
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_count_recurrence
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_ratio_from_count
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_ratio_one_lt
#print axioms SixBirdsBH.Thermodynamics.FusionShell.catalan_ratio_step_strict
#print axioms SixBirdsBH.Thermodynamics.FusionShell.entropy_increment
#print axioms SixBirdsBH.Thermodynamics.FusionShell.sqrt_gap_product
#print axioms SixBirdsBH.Thermodynamics.FusionShell.mass_gap_pos
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_closed_form
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_pos
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_step_strict
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_strictMono_shift
#print axioms SixBirdsBH.Thermodynamics.FusionShell.beta_zero
#print axioms SixBirdsBH.Thermodynamics.FusionShell.finite_identified_branch
#print axioms SixBirdsBH.Thermodynamics.FusionShell.actual_code_positive_increasing
#print axioms SixBirdsBH.Thermodynamics.FusionShell.no_positive_comparison_below_three
