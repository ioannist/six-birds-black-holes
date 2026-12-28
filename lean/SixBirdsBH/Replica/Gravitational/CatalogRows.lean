import SixBirdsBH.Foundation.ClockLaw
import SixBirdsBH.Prediction.EntropyConditional.Rows

/-! Finite SAME-alpha catalog rows and their deterministic perturbation return.

The retained source alpha is a parameter, not a resampled random variable.
Only the finite preparation label is uniform. Current and next observations
use that SAME label and that SAME alpha, with each conditional preparation
already normalized before its bins are supplied to this file.

This leaf proves actual finite Bayes-row stability from joint/marginal errors.
It does not formalize Gaussian integration, independence, concentration, an
infinite ensemble, or a physical gravitational source identification. Those
arguments must earn the error hypotheses used below. In particular no desired
conditional-row conclusion is an input to the perturbation theorem.

Source-only construction: compiler acceptance is to be established separately.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Replica.Gravitational

open SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Singularity.Crowding (TV TV_nonneg TV_le_one)
open SixBirdsBH.Evaporation

variable {A L X Y Z : Type*}
  [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- The finite empirical joint for one fixed retained source. In particular
there is no independent label drawn for the next observation. -/
def catalogJoint (alpha : A) (current : A → L → Y) (next : A → L → Z) :
    FiniteLaw (Y × Z) :=
  trueJoint (FiniteLaw.uniform L) (current alpha) (next alpha)

def catalogCurrent (alpha : A) (current : A → L → Y) : FiniteLaw Y :=
  (FiniteLaw.uniform L).push (current alpha)

/-- The actual posterior row; its unsupported extension is the owned fallback. -/
def catalogRow (alpha : A) (current : A → L → Y) (next : A → L → Z)
    (y : Y) : FiniteLaw Z :=
  trueRow (FiniteLaw.uniform L) (current alpha) (next alpha) y

/-- Population rows are also derived from their actual finite joint. -/
def populationCurrent (nu : FiniteLaw (Y × Z)) : FiniteLaw Y :=
  nu.push Prod.fst

def populationRow (nu : FiniteLaw (Y × Z)) (y : Y) : FiniteLaw Z :=
  trueRow nu Prod.fst Prod.snd y

theorem catalog_joint_mass (alpha : A) (current : A → L → Y) (next : A → L → Z)
    (y : Y) (z : Z) :
    (catalogJoint alpha current next).mass (y, z) =
      ∑ label : L, if current alpha label = y ∧ next alpha label = z
        then (Fintype.card L : ℝ)⁻¹ else 0 := by
  simp only [catalogJoint, trueJoint, FiniteLaw.push, FiniteLaw.uniform,
    Prod.mk.injEq]

theorem catalog_current_mass (alpha : A) (current : A → L → Y) (y : Y) :
    (catalogCurrent alpha current).mass y =
      ∑ label : L, if current alpha label = y
        then (Fintype.card L : ℝ)⁻¹ else 0 := by
  rfl

theorem catalog_joint_disintegration (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (y : Y) (z : Z) :
    (catalogJoint alpha current next).mass (y, z) =
      (catalogCurrent alpha current).mass y *
        (catalogRow alpha current next y).mass z :=
  actual_joint_disintegration _ _ _ _ _

theorem population_joint_disintegration (nu : FiniteLaw (Y × Z)) (y : Y) (z : Z) :
    nu.mass (y, z) =
      (populationCurrent nu).mass y * (populationRow nu y).mass z := by
  have hj : trueJoint nu Prod.fst Prod.snd = nu := by
    apply FiniteLaw.ext
    intro pair
    simp [trueJoint, FiniteLaw.push]
  simpa only [hj, populationCurrent, populationRow] using
    actual_joint_disintegration nu Prod.fst Prod.snd y z

theorem catalog_current_sum_joint (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (y : Y) :
    (catalogCurrent alpha current).mass y =
      ∑ z, (catalogJoint alpha current next).mass (y, z) := by
  simp_rw [catalog_joint_disintegration]
  rw [← Finset.mul_sum, (catalogRow alpha current next y).total, mul_one]

theorem population_current_sum_joint (nu : FiniteLaw (Y × Z)) (y : Y) :
    (populationCurrent nu).mass y = ∑ z, nu.mass (y, z) := by
  simp_rw [population_joint_disintegration]
  rw [← Finset.mul_sum, (populationRow nu y).total, mul_one]

theorem catalog_supported_row_mass (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (y : Y) (z : Z)
    (hy : 0 < (catalogCurrent alpha current).mass y) :
    (catalogRow alpha current next y).mass z =
      (catalogJoint alpha current next).mass (y, z) /
        (catalogCurrent alpha current).mass y := by
  apply (eq_div_iff (ne_of_gt hy)).mpr
  rw [catalog_joint_disintegration]
  ring

/-- No unsupported row is silently replaced by a zero-mass pseudo-law. -/
theorem catalog_unsupported_row (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (y : Y)
    (hy : (catalogCurrent alpha current).mass y = 0) :
    catalogRow alpha current next y =
      (FiniteLaw.uniform L).mixture (fun label => FiniteLaw.point (next alpha label)) :=
  true_row_unsupported _ _ _ _ hy

/-- The core algebraic estimate. Both rows are actual derived Bayes rows, and
the numerator is the actual current-row slice of the joint-law L1 error. -/
theorem source_row_weighted_l1 (mu : FiniteLaw X) (current : X → Y)
    (next : X → Z) (nu : FiniteLaw (Y × Z)) (y : Y) :
    (mu.push current).mass y *
        (∑ z, |(trueRow mu current next y).mass z - (populationRow nu y).mass z|) ≤
      (∑ z, |(trueJoint mu current next).mass (y, z) - nu.mass (y, z)|) +
        |(mu.push current).mass y - (populationCurrent nu).mass y| := by
  have hcell (z : Z) :
      (mu.push current).mass y *
          |(trueRow mu current next y).mass z - (populationRow nu y).mass z| ≤
        |(trueJoint mu current next).mass (y, z) - nu.mass (y, z)| +
          |(mu.push current).mass y - (populationCurrent nu).mass y| *
            (populationRow nu y).mass z := by
    have he :
        (mu.push current).mass y *
            ((trueRow mu current next y).mass z - (populationRow nu y).mass z) =
          ((trueJoint mu current next).mass (y, z) - nu.mass (y, z)) +
            ((populationCurrent nu).mass y - (mu.push current).mass y) *
              (populationRow nu y).mass z := by
      rw [actual_joint_disintegration, population_joint_disintegration]
      ring
    calc
      _ = |(mu.push current).mass y *
          ((trueRow mu current next y).mass z - (populationRow nu y).mass z)| := by
        rw [abs_mul, abs_of_nonneg ((mu.push current).nonneg y)]
      _ = |((trueJoint mu current next).mass (y, z) - nu.mass (y, z)) +
          ((populationCurrent nu).mass y - (mu.push current).mass y) *
            (populationRow nu y).mass z| := congrArg abs he
      _ ≤ |(trueJoint mu current next).mass (y, z) - nu.mass (y, z)| +
          |((populationCurrent nu).mass y - (mu.push current).mass y) *
            (populationRow nu y).mass z| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_of_nonneg ((populationRow nu y).nonneg z),
          abs_sub_comm ((populationCurrent nu).mass y) ((mu.push current).mass y)]
  calc
    _ = ∑ z, (mu.push current).mass y *
        |(trueRow mu current next y).mass z - (populationRow nu y).mass z| :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ z, (|(trueJoint mu current next).mass (y, z) - nu.mass (y, z)| +
        |(mu.push current).mass y - (populationCurrent nu).mass y| *
          (populationRow nu y).mass z) := Finset.sum_le_sum (fun z _ => hcell z)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, (populationRow nu y).total,
        mul_one]

/-- A nonrare population row remains empirically supported. Its TV error is
earned from the actual joint-row L1 error and actual marginal discrepancy.
The explicit denominator is positive by `eps < p0`; rare rows are not charged.
-/
theorem source_nonrare_row_stability (mu : FiniteLaw X) (current : X → Y)
    (next : X → Z) (nu : FiniteLaw (Y × Z)) (y : Y) (p0 eps eta : ℝ)
    (hpop : p0 ≤ (populationCurrent nu).mass y) (hgap : eps < p0)
    (hmarg : |(mu.push current).mass y - (populationCurrent nu).mass y| ≤ eps)
    (hjoint : (∑ z, |(trueJoint mu current next).mass (y, z) - nu.mass (y, z)|) ≤ eta) :
    p0 - eps ≤ (mu.push current).mass y ∧
      0 < (mu.push current).mass y ∧
      TV (trueRow mu current next y) (populationRow nu y) ≤
        min 1 ((eta + eps) / (2 * (p0 - eps))) := by
  have hlower : p0 - eps ≤ (mu.push current).mass y := by
    have h := (abs_le.mp hmarg).1
    linarith
  have hden : 0 < p0 - eps := sub_pos.mpr hgap
  have hsupport : 0 < (mu.push current).mass y := hden.trans_le hlower
  have hweighted := source_row_weighted_l1 mu current next nu y
  have hsum : (mu.push current).mass y *
      (∑ z, |(trueRow mu current next y).mass z - (populationRow nu y).mass z|) ≤
        eta + eps := by linarith
  have htv : TV (trueRow mu current next y) (populationRow nu y) ≤
      (eta + eps) / (2 * (p0 - eps)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).mpr
    have hscale :
        TV (trueRow mu current next y) (populationRow nu y) * (2 * (p0 - eps)) ≤
          TV (trueRow mu current next y) (populationRow nu y) *
            (2 * (mu.push current).mass y) :=
      mul_le_mul_of_nonneg_left (by linarith) (TV_nonneg _ _)
    calc
      _ ≤ TV (trueRow mu current next y) (populationRow nu y) *
          (2 * (mu.push current).mass y) := hscale
      _ ≤ eta + eps := by
        unfold TV
        nlinarith [hsum]
  exact ⟨hlower, hsupport, le_min (TV_le_one _ _) htv⟩

/-- Direct SAME-alpha specialization. The hypotheses are cell/marginal errors,
not a supplied row comparison or a supplied empirical conditional kernel. -/
theorem catalog_nonrare_row_stability (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (nu : FiniteLaw (Y × Z)) (y : Y) (p0 eps eta : ℝ)
    (hpop : p0 ≤ (populationCurrent nu).mass y) (hgap : eps < p0)
    (hmarg : |(catalogCurrent alpha current).mass y - (populationCurrent nu).mass y| ≤ eps)
    (hjoint : (∑ z, |(catalogJoint alpha current next).mass (y, z) - nu.mass (y, z)|) ≤ eta) :
    p0 - eps ≤ (catalogCurrent alpha current).mass y ∧
      0 < (catalogCurrent alpha current).mass y ∧
      TV (catalogRow alpha current next y) (populationRow nu y) ≤
        min 1 ((eta + eps) / (2 * (p0 - eps))) :=
  source_nonrare_row_stability (FiniteLaw.uniform L) (current alpha) (next alpha)
    nu y p0 eps eta hpop hgap hmarg hjoint

/-- A global finite joint L1 bound supplies every row-slice L1 bound. -/
theorem catalog_row_l1_le_joint_l1 (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (nu : FiniteLaw (Y × Z)) (y : Y) :
    (∑ z, |(catalogJoint alpha current next).mass (y, z) - nu.mass (y, z)|) ≤
      ∑ pair : Y × Z, |(catalogJoint alpha current next).mass pair - nu.mass pair| := by
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (fun yy _ => Finset.sum_nonneg (fun z _ => abs_nonneg
      ((catalogJoint alpha current next).mass (yy, z) - nu.mass (yy, z))))
    (Finset.mem_univ y)

/-- Marginal error can also be earned from the actual joint slice. -/
theorem catalog_marginal_error_le_row_l1 (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (nu : FiniteLaw (Y × Z)) (y : Y) :
    |(catalogCurrent alpha current).mass y - (populationCurrent nu).mass y| ≤
      ∑ z, |(catalogJoint alpha current next).mass (y, z) - nu.mass (y, z)| := by
  rw [catalog_current_sum_joint alpha current next y, population_current_sum_joint,
    ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The advertised joint-L1 plus marginal-error interface, with supported
empirical denominator and no geometric or concentration theorem as a premise. -/
theorem catalog_nonrare_row_stability_of_joint_l1 (alpha : A) (current : A → L → Y)
    (next : A → L → Z) (nu : FiniteLaw (Y × Z)) (y : Y) (p0 eps eta : ℝ)
    (hpop : p0 ≤ (populationCurrent nu).mass y) (hgap : eps < p0)
    (hmarg : |(catalogCurrent alpha current).mass y - (populationCurrent nu).mass y| ≤ eps)
    (hjoint : (∑ pair : Y × Z,
      |(catalogJoint alpha current next).mass pair - nu.mass pair|) ≤ eta) :
    p0 - eps ≤ (catalogCurrent alpha current).mass y ∧
      0 < (catalogCurrent alpha current).mass y ∧
      TV (catalogRow alpha current next y) (populationRow nu y) ≤
        min 1 ((eta + eps) / (2 * (p0 - eps))) :=
  catalog_nonrare_row_stability alpha current next nu y p0 eps eta hpop hgap hmarg
    ((catalog_row_l1_le_joint_l1 alpha current next nu y).trans hjoint)

/-- Optional one-budget interface: global joint L1 error controls its marginal
as well. This is weaker than supplying a sharper independent marginal budget.
-/
theorem catalog_nonrare_row_stability_of_single_budget (alpha : A)
    (current : A → L → Y) (next : A → L → Z) (nu : FiniteLaw (Y × Z))
    (y : Y) (p0 eta : ℝ) (hpop : p0 ≤ (populationCurrent nu).mass y)
    (hgap : eta < p0) (hjoint : (∑ pair : Y × Z,
      |(catalogJoint alpha current next).mass pair - nu.mass pair|) ≤ eta) :
    p0 - eta ≤ (catalogCurrent alpha current).mass y ∧
      0 < (catalogCurrent alpha current).mass y ∧
      TV (catalogRow alpha current next y) (populationRow nu y) ≤
        min 1 (eta / (p0 - eta)) := by
  have hmarg := (catalog_marginal_error_le_row_l1 alpha current next nu y).trans
    ((catalog_row_l1_le_joint_l1 alpha current next nu y).trans hjoint)
  have h := catalog_nonrare_row_stability_of_joint_l1 alpha current next nu y
    p0 eta eta hpop hgap hmarg hjoint
  have he : (eta + eta) / (2 * (p0 - eta)) = eta / (p0 - eta) := by
    field_simp [ne_of_gt (sub_pos.mpr hgap)] <;> ring
  simpa only [he] using h

/-- Accepted clock wrapper: the label is sampled once before a clock is attached.
The same fixed alpha remains an external parameter of every readout. -/
def catalogHostLaw {n : ℕ} (clock : EvaporationClock n) :
    FiniteLaw (EvaporationClock n × L) :=
  (FiniteLaw.uniform L).atClock clock

theorem catalog_host_mass {n : ℕ} (clock : EvaporationClock n)
    (host : EvaporationClock n × L) :
    (catalogHostLaw clock).mass host =
      if host.1 = clock then (Fintype.card L : ℝ)⁻¹ else 0 := by
  simpa only [catalogHostLaw, FiniteLaw.uniform] using
    FiniteLaw.atClock_mass (FiniteLaw.uniform L) clock host

theorem catalog_host_next_retains_source {n : ℕ} (alpha : A)
    (host : EvaporationClock n × L) :
    (alpha, (scheduleMicroNext host).2) = (alpha, host.2) := rfl

#print axioms catalog_joint_mass
#print axioms catalog_current_mass
#print axioms catalog_joint_disintegration
#print axioms population_joint_disintegration
#print axioms catalog_current_sum_joint
#print axioms population_current_sum_joint
#print axioms catalog_supported_row_mass
#print axioms catalog_unsupported_row
#print axioms source_row_weighted_l1
#print axioms source_nonrare_row_stability
#print axioms catalog_nonrare_row_stability
#print axioms catalog_row_l1_le_joint_l1
#print axioms catalog_marginal_error_le_row_l1
#print axioms catalog_nonrare_row_stability_of_joint_l1
#print axioms catalog_nonrare_row_stability_of_single_budget
#print axioms catalog_host_mass
#print axioms catalog_host_next_retains_source

end SixBirdsBH.Replica.Gravitational
