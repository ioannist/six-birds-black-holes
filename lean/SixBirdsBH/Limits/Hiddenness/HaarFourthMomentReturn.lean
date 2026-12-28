import SixBirdsBH.Limits.Hiddenness.HaarVarianceCertificate
import SixBirdsBH.Limits.Hiddenness.NativeIidConclusion

/-!
# Uniform Haar Fourth-Moment Bound (`2048/175 < 12`), `FourthMoment`, and Variance-Free `selected` (A3.3b Module 4)

Completes A3.3b (`prop:iid`) by proving:
1. Uniform symbolic scalar inequality for all `a, b ≥ 1`, `D = a * b ≥ 4`, `0 < r ≤ D`:
   `haarVarianceExpr a b r ≤ 2048 / (175 * r^2 * D^2) < 12 / (r^2 * D^2)`,
   dropping the negative numerator term `-5 * (D^2 - 1)` only after establishing nonnegativity
   of every multiplying factor and strict positivity of the denominator.
2. Exact centered-integral identity on literal `haarCenteredPurityMoment cut ρ μ 1`:
   `haarCenteredPurityMoment cut ρ (invariantPurity a b r) 1 = E[Y^2] - (invariantPurity a b r)^2`,
   using integrability under `frameHaar`, `IsProbabilityMeasure frameHaar`, `|x - μ|^2 = (x - μ)^2`,
   and Module 3's exact mean `E[Y] = invariantPurity a b r`.
3. Public exports:
   - `haar_fourth_moment_sharp` (`≤ 2048 / (175 * r^2 * D^2)`);
   - `haar_fourth_moment : HaarOrbitInputs.FourthMoment` (`≤ 12 / (r^2 * D^2)`);
   - `haar_fourth_moment_schedules` (application to classical and quantum schedules);
   - `native_iid_selected_without_variance` (complete conclusion and remaining arguments of
     `NativeIidConclusion.selected` with `variance : FourthMoment` discharged internally).
-/

noncomputable section

namespace SixBirdsBH.Limits.Hiddenness.HaarVariance

open Matrix SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
open SixBirdsBH.Limits.Hiddenness.HaarCommutant
open SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
open SixBirdsBH.Limits.Hiddenness.NativeIidConclusion
open SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn
open SixBirdsBH.Limits.NativeMomentPurity (invariantPurity)
open SixBirdsBH.Limits.NativeEscapeApplicability
open SixBirdsBH.Limits.Hiddenness.AdjacentHaarComparison
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open MeasureTheory
open scoped Matrix BigOperators

local instance haarRetMatrixMeasurable {I : Type*} [Fintype I] [DecidableEq I] :
    MeasurableSpace (Matrix I I ℂ) := borel _
local instance haarRetMatrixBorel {I : Type*} [Fintype I] [DecidableEq I] :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance haarRetUnitaryCompact {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance haarRetFrameHaarProb {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

/-! ### Section 1: Uniform Scalar Bound `haarVarianceExpr a b r ≤ 2048 / (175 * r^2 * D^2) < 12 / (r^2 * D^2)` -/

/-- Uniform scalar bound on the exact variance expression for `a, b ≥ 1`, `D = a * b ≥ 4`, `0 < r ≤ D`. -/
theorem haarVarianceExpr_le_sharp {a b r : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : 4 ≤ a * b) (hr0 : 0 < r) (hrD : r ≤ a * b) :
    haarVarianceExpr a b r ≤ 2048 / (175 * r ^ 2 * (a * b) ^ 2) := by
  set D : ℝ := a * b
  have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith
  have hDr : 0 ≤ D - r := by linarith
  have hD2_pos : 0 < D ^ 2 := by nlinarith
  have hD2m1_pos : 0 < D ^ 2 - 1 := by nlinarith
  have hD2m4_pos : 0 < D ^ 2 - 4 := by nlinarith
  have hD2m9_pos : 0 < D ^ 2 - 9 := by nlinarith
  have hden_pos : 0 < r ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2 := by positivity
  -- Component inequalities from `a, b ≥ 1`, `D ≥ 4`, `0 < r ≤ D`
  have hab_sq : (a ^ 2 - 1) * (b ^ 2 - 1) ≤ D ^ 2 := by
    have : D ^ 2 - (a ^ 2 - 1) * (b ^ 2 - 1) = a ^ 2 + b ^ 2 - 1 := by simp only [D]; ring
    nlinarith
  have hDr_sq : (D - r) ^ 2 ≤ D ^ 2 := by nlinarith
  have hD2p11 : D ^ 2 + 11 ≤ (27 / 16 : ℝ) * D ^ 2 := by nlinarith
  have hD2m1_ge : (15 / 16 : ℝ) * D ^ 2 ≤ D ^ 2 - 1 := by nlinarith
  have hD2m4_ge : (3 / 4 : ℝ) * D ^ 2 ≤ D ^ 2 - 4 := by nlinarith
  have hD2m9_ge : (7 / 16 : ℝ) * D ^ 2 ≤ D ^ 2 - 9 := by nlinarith
  -- Step 1: Drop the negative summand `-5 * (D^2 - 1)` after proving nonnegativity of its cofactor
  have hfac_nn : 0 ≤ 2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) := by positivity
  have hnum_drop :
      2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) * (r * (D - r) * (D ^ 2 + 11) - 5 * (D ^ 2 - 1)) ≤
      2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) * (r * (D - r) * (D ^ 2 + 11)) := by
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    linarith
  -- Step 2: Upper-bound the positive numerator by `2 * (27/16) * r * D^6`
  have hnum_ub :
      2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) * (r * (D - r) * (D ^ 2 + 11)) ≤
      2 * (27 / 16 : ℝ) * r * D ^ 6 := by
    have h1 : (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) ^ 2 ≤ D ^ 2 * D ^ 2 :=
      mul_le_mul hab_sq hDr_sq (sq_nonneg _) (by positivity)
    have h2 : (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) ^ 2 * (D ^ 2 + 11) ≤
        (D ^ 2 * D ^ 2) * ((27 / 16 : ℝ) * D ^ 2) :=
      mul_le_mul h1 hD2p11 (by positivity) (by positivity)
    have h3 : 2 * r * ((a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) ^ 2 * (D ^ 2 + 11)) ≤
        2 * r * ((D ^ 2 * D ^ 2) * ((27 / 16 : ℝ) * D ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- Step 3: Lower-bound the positive denominator by `(7/16) * (3/4) * (15/16)^2 * r^3 * D^8`
  have hden_lb :
      ((7 / 16 : ℝ) * (3 / 4 : ℝ) * (15 / 16 : ℝ) ^ 2) * (r ^ 3 * D ^ 8) ≤
      r ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2 := by
    have h1 : ((7 / 16 : ℝ) * D ^ 2) * ((3 / 4 : ℝ) * D ^ 2) ≤ (D ^ 2 - 9) * (D ^ 2 - 4) :=
      mul_le_mul hD2m9_ge hD2m4_ge (by positivity) (by positivity)
    have h2 : ((15 / 16 : ℝ) * D ^ 2) ^ 2 ≤ (D ^ 2 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD2m1_ge 2
    have h3 : (((7 / 16 : ℝ) * D ^ 2) * ((3 / 4 : ℝ) * D ^ 2)) * (((15 / 16 : ℝ) * D ^ 2) ^ 2) ≤
        ((D ^ 2 - 9) * (D ^ 2 - 4)) * (D ^ 2 - 1) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r ^ 3 by positivity)
    linarith
  -- Step 4: Combine via `div_le_div`
  have hden_lb_pos : 0 < ((7 / 16 : ℝ) * (3 / 4 : ℝ) * (15 / 16 : ℝ) ^ 2) * (r ^ 3 * D ^ 8) := by
    positivity
  calc haarVarianceExpr a b r
      = (2 * (a ^ 2 - 1) * (b ^ 2 - 1) * (D - r) *
          (r * (D - r) * (D ^ 2 + 11) - 5 * (D ^ 2 - 1))) /
          (r ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) := rfl
    _ ≤ (2 * (27 / 16 : ℝ) * r * D ^ 6) /
          (r ^ 3 * (D ^ 2 - 9) * (D ^ 2 - 4) * (D ^ 2 - 1) ^ 2) :=
          div_le_div_of_nonneg_right (hnum_drop.trans hnum_ub) hden_pos.le
    _ ≤ (2 * (27 / 16 : ℝ) * r * D ^ 6) /
          (((7 / 16 : ℝ) * (3 / 4 : ℝ) * (15 / 16 : ℝ) ^ 2) * (r ^ 3 * D ^ 8)) :=
          div_le_div_of_nonneg_left (by positivity) hden_lb_pos hden_lb
    _ = 2048 / (175 * r ^ 2 * D ^ 2) := by
          have hr_ne : r ≠ 0 := hr0.ne'
          have hD_ne : D ≠ 0 := by linarith
          field_simp [hr_ne, hD_ne]
          norm_num

theorem sharp_const_lt_twelve {r D : ℝ} (hr0 : 0 < r) (hD0 : 0 < D) :
    2048 / (175 * r ^ 2 * D ^ 2) < 12 / (r ^ 2 * D ^ 2) := by
  have hpos : 0 < r ^ 2 * D ^ 2 := by positivity
  rw [show 2048 / (175 * r ^ 2 * D ^ 2) = (2048 / 175 : ℝ) / (r ^ 2 * D ^ 2) by ring]
  exact div_lt_div_of_pos_right (by norm_num) hpos

/-! ### Section 2: Centered-Integral Identity on Literal `haarCenteredPurityMoment cut ρ μ 1` -/

/-- Exact centered second-moment identity on the actual `frameHaar` integral:
`haarCenteredPurityMoment cut ρ (invariantPurity a b r) 1 = E[Y^2] - (invariantPurity a b r)^2`. -/
theorem haarCenteredPurityMoment_one_eq_variance {W R B : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) (h4 : 4 ≤ Fintype.card (Basis W)) {ρ : Density (Basis W)} {r : ℕ}
    (hr : 0 < r) (horb : Orbit ρ r) :
    let a : ℝ := (Fintype.card (Basis R) : ℝ)
    let b : ℝ := (Fintype.card (Basis B) : ℝ)
    haarCenteredPurityMoment cut ρ (invariantPurity a b r) 1 =
      (∫ U : Matrix.unitaryGroup (Basis W) ℂ,
          (cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))) ^ 2
            ∂frameHaar) -
        (invariantPurity a b r) ^ 2 := by
  intro a b
  set μ : ℝ := invariantPurity a b r
  let f : Matrix.unitaryGroup (Basis W) ℂ → ℝ :=
    fun U => cutPurity cut (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property))
  have hf_int : Integrable f frameHaar := by
    have heq : f = fun U => inner ℝ (cutSwapPadded cut 1 1)
        (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ)) := by
      funext U
      have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ) =
          densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
        kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
      rw [hact, cutSwapPadded_inner_densityPower4s cut 1 1 (by decide), pow_one]
    rw [heq]
    exact ((innerSL ℝ (cutSwapPadded cut 1 1)).continuous.comp
      (kCopyAction_unitary_continuous 4 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun U => (f U) ^ 2) frameHaar := by
    have heq : (fun U => (f U) ^ 2) = fun U => inner ℝ (cutSwapPadded cut 1 2)
        (kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ)) := by
      funext U
      have hact : kCopyAction 4 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)
          (densityPower4s 1 ρ) =
          densityPower4s 1 (ρ.encode U.val (Matrix.mem_unitaryGroup_iff'.mp U.property)) :=
        kCopyAction_densityPower4s 1 U.val (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ
      rw [hact, cutSwapPadded_inner_densityPower4s cut 1 2 (by decide)]
    rw [heq]
    exact ((innerSL ℝ (cutSwapPadded cut 1 2)).continuous.comp
      (kCopyAction_unitary_continuous 4 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Matrix.unitaryGroup (Basis W) ℂ,
      |f U - μ| ^ (2 * 1) = (f U) ^ 2 - (2 * μ) * f U + μ ^ 2 := fun U => by
    rw [mul_one, sq_abs]; ring
  have hmean : (∫ U : Matrix.unitaryGroup (Basis W) ℂ, f U ∂frameHaar) = μ :=
    haarIntegral_cutPurity_eq_invariantPurity cut h4 hr horb
  unfold haarCenteredPurityMoment
  change (∫ U : Matrix.unitaryGroup (Basis W) ℂ, |f U - μ| ^ (2 * 1) ∂frameHaar) =
    (∫ U : Matrix.unitaryGroup (Basis W) ℂ, (f U) ^ 2 ∂frameHaar) - μ ^ 2
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hlin1 : Integrable (fun U => (2 * μ) * f U) frameHaar := hf_int.const_mul (2 * μ)
  have hlin2 : Integrable (fun U => (f U) ^ 2 - (2 * μ) * f U) frameHaar := hf2_int.sub hlin1
  have hconst_int : Integrable (fun _ : Matrix.unitaryGroup (Basis W) ℂ => μ ^ 2) frameHaar :=
    integrable_const _
  rw [MeasureTheory.integral_add hlin2 hconst_int, MeasureTheory.integral_sub hf2_int hlin1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, hmean]
  ring

/-! ### Section 3: Main Public Exports (`FourthMoment`, Schedules, and Variance-Free `selected`) -/

/-- Sharp uniform Haar fourth-moment bound (`2048 / (175 * r^2 * D^2)`). -/
theorem haar_fourth_moment_sharp (W R B : Type) [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (cut : W ≃ R ⊕ B) (ρ : Density (Basis W)) (r : ℕ)
    (h4 : 4 ≤ Fintype.card (Basis W)) (hr0 : 0 < r) (hrD : r ≤ Fintype.card (Basis W))
    (horb : Orbit ρ r) :
    haarCenteredPurityMoment cut ρ
      (invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis B)) r) 1 ≤
      2048 / (175 * (r : ℝ) ^ 2 * (Fintype.card (Basis W) : ℝ) ^ 2) := by
  have hD_eq : (Fintype.card (Basis W) : ℝ) =
      (Fintype.card (Basis R) : ℝ) * (Fintype.card (Basis B) : ℝ) := by
    have hnat : Fintype.card (Basis W) = Fintype.card (Basis R) * Fintype.card (Basis B) := by
      simpa [Fintype.card_prod] using Fintype.card_congr (cutBasisEquiv cut)
    exact_mod_cast hnat
  have ha1 : (1 : ℝ) ≤ (Fintype.card (Basis R) : ℝ) := by
    have : 0 < Fintype.card (Basis R) := Fintype.card_pos
    exact_mod_cast this
  have hb1 : (1 : ℝ) ≤ (Fintype.card (Basis B) : ℝ) := by
    have : 0 < Fintype.card (Basis B) := Fintype.card_pos
    exact_mod_cast this
  have hD4 : (4 : ℝ) ≤ (Fintype.card (Basis R) : ℝ) * (Fintype.card (Basis B) : ℝ) := by
    rw [← hD_eq]; exact_mod_cast h4
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hrle : (r : ℝ) ≤ (Fintype.card (Basis R) : ℝ) * (Fintype.card (Basis B) : ℝ) := by
    rw [← hD_eq]; exact_mod_cast hrD
  rw [haarCenteredPurityMoment_one_eq_variance cut h4 hr0 horb,
    haarVariance_cutPurity_eq cut h4 hr0 horb, hD_eq]
  exact haarVarianceExpr_le_sharp ha1 hb1 hD4 hrpos hrle

/-- **Discharged `HaarOrbitInputs.FourthMoment` theorem (zero symbolic/external premises):**
For all cuts, `4 ≤ D`, `0 < r ≤ D`, and `Orbit ρ r`,
`haarCenteredPurityMoment cut ρ (invariantPurity a b r) 1 ≤ 12 / (r^2 * D^2)`. -/
theorem haar_fourth_moment : HaarOrbitInputs.FourthMoment := by
  intro W R B _ _ _ _ _ _ cut ρ r h4 hr0 hrD horb
  have hsharp := haar_fourth_moment_sharp W R B cut ρ r h4 hr0 hrD horb
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hDpos : (0 : ℝ) < (Fintype.card (Basis W) : ℝ) := by
    have : (4 : ℝ) ≤ (Fintype.card (Basis W) : ℝ) := by exact_mod_cast h4
    linarith
  exact hsharp.trans (sharp_const_lt_twelve hrpos hDpos).le

/-- Classical and quantum schedule specialization with `FourthMoment` discharged internally. -/
theorem haar_fourth_moment_schedules {D F Z : Type} [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] {N : ℕ}
    (hN : 2 ≤ N) (order : Wires D F Z ≃ Fin N) (c : EvaporationClock N)
    (l : NativeRows.ClassicalCatalog D F) (f : F → Bool) :
    haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z := Z) l.1 l.2).marginalRight (mean N 0 c.val) 1 ≤
      12 / ((2 : ℝ) ^ N) ^ 2 ∧
    haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight
          (mean N (Fintype.card D) c.val) 1 ≤
      12 / (((2 : ℝ) ^ Fintype.card D) ^ 2 * ((2 : ℝ) ^ N) ^ 2) :=
  HaarOrbitInputs.specialize haar_fourth_moment hN order c l f

/-- **Complete Credited `prop:iid` Application (`NativeIidConclusion.selected` with ZERO `variance` premise):**
Retains the exact conclusion and remaining arguments of `NativeIidConclusion.selected`,
discharging `variance : FourthMoment` internally via `haar_fourth_moment`. -/
theorem native_iid_selected_without_variance (pub : MeckesMeckesCor17)
    (published5 : bhhThm5Qubits) (published128 : bhhPublished128)
    (hinj : Function.Injective localUnitary) (hdet : ∀ j, (localUnitary j).val.det = 1)
    (halg : ∀ j a b, IsAlgebraic ℚ ((localUnitary j).val a b))
    (hi : ∀ j, (localUnitary j).valᴴ = (localUnitary (inverseIndex j)).val)
    (letters : ∀ g : NativeLetter Bool, ∃ p : Phase,
      scalar p • g.matrix ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val)))
    (central : ∀ p : Phase, scalar p ^ 4 = 1 →
      scalar p⁻¹ • (1 : Op Site) ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val))) :
    ∃ k : ℝ, 0 < k ∧ NativeIidConclusion.Conclusion k :=
  NativeIidConclusion.selected pub haar_fourth_moment published5 published128
    hinj hdet halg hi letters central

end SixBirdsBH.Limits.Hiddenness.HaarVariance
