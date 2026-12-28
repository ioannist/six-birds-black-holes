import SixBirdsBH.Interior.Tolerance.Threshold
import SixBirdsBH.Interior.OptimumProducts

/-! Three exact source-owned zero-recovery theorems with their original gates.
The separate low-catalog adapter constructs an exact factor and derives its
radius from zero loss; it does not assume a zero-radius conclusion. -/
namespace SixBirdsBH.Interior.Tolerance
variable {X Q R : Type}

theorem equality_descent_iff_exact_and_allowed (P : FiniteCenterPackage X Q R) :
    Nonempty (ApproximateFactor P Eq) ↔
    LessMore.FactorsThrough P.q P.h ∧ AllOutputsAllowed P := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f.value, f.respects⟩, ?_⟩
    intro x
    have ha := f.allowed (reachedMap P.q x)
    rw [f.respects x] at ha
    exact ha
  · rintro ⟨⟨phi, hp⟩, ha⟩
    refine ⟨⟨phi, ?_, hp⟩⟩
    intro c
    rcases reached_surjective P.q c with ⟨x, hx⟩
    have hpx : phi (reachedMap P.q x) = P.h x := hp x
    rw [← hx, hpx]
    exact ha x

theorem zeroRadius_iff_zeroDescent (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : NonnegativeLoss R R) (hc : ∀ c, CatalogNonempty P c) :
    GlobalRadius P d hc = 0 ↔
      Nonempty (ApproximateFactor P (fun a b => d.loss a b = 0)) := by
  constructor
  · intro hr
    rcases (radius_threshold_iff_descent P d hc ⟨0, le_refl _⟩).1 (le_of_eq hr) with ⟨f⟩
    exact ⟨⟨f.value, f.allowed,
      fun x => le_antisymm (f.respects x) (d.nonnegative _ _)⟩⟩
  · rintro ⟨f⟩
    have hle : GlobalRadius P d hc ≤ 0 :=
      (radius_threshold_iff_descent P d hc ⟨0, le_refl _⟩).2
        ⟨⟨f.value, f.allowed, fun x => le_of_eq (f.respects x)⟩⟩
    exact le_antisymm hle (globalRadius_nonnegative P d hc)

theorem TDR_T3_metric_zero_recovery (P : FiniteCenterPackage X Q R) [DecidableEq Q]
    (d : RationalMetric R) (hc : ∀ c, CatalogNonempty P c) :
    GlobalRadius P (dissimilarityLoss d.toRationalDissimilarity) hc = 0 ↔
      LessMore.FactorsThrough P.q P.h ∧ AllOutputsAllowed P := by
  rw [← equality_descent_iff_exact_and_allowed P]
  rw [zeroRadius_iff_zeroDescent]
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨f.value, f.allowed, fun x => d.separates _ _ (f.respects x)⟩⟩
  · rintro ⟨f⟩
    refine ⟨⟨f.value, f.allowed, ?_⟩⟩
    intro x
    change d.dist (f.value (reachedMap P.q x)) (P.h x) = 0
    rw [f.respects x, d.self]

end SixBirdsBH.Interior.Tolerance

noncomputable section
namespace SixBirdsBH.Interior.Surrogates
open SixBirdsBH.Interior.Tolerance
open SixBirdsBH.Interior.NonIsometric

/-- An actual map on the reached low-code catalog, with the prescribed singleton
center at each independent source. -/
def lowExactFactor : ApproximateFactor lowPackage Eq where
  value c := if c.val then 0 else 1
  allowed := by
    intro c
    change (if c.val then (0 : Rat) else 1) ∈ [if c.val then 0 else 1]
    simp
  respects := by intro b; rfl

theorem low_exact_target_factorization : LessMore.FactorsThrough lowPackage.q lowPackage.h :=
  ⟨lowExactFactor.value,lowExactFactor.respects⟩

/-- Admissibility is recovered from the constructed factor, not supplied as a
conclusion in a package record. -/
theorem low_constructed_outputs_allowed : AllOutputsAllowed lowPackage := by
  intro b
  have ha := lowExactFactor.allowed (reachedMap lowPackage.q b)
  rw [lowExactFactor.respects b] at ha
  exact ha

def lowZeroLossFactor : ApproximateFactor lowPackage (fun a b => loss.loss a b=0) where
  value := lowExactFactor.value
  allowed := lowExactFactor.allowed
  respects := by
    intro b
    change |lowExactFactor.value (reachedMap lowPackage.q b)-lowPackage.h b|=0
    rw [lowExactFactor.respects b]
    simp

theorem low_zero_radius_from_constructed_factor : GlobalRadius lowPackage loss low_feasible=0 :=
  (zeroRadius_iff_zeroDescent lowPackage loss low_feasible).2 ⟨lowZeroLossFactor⟩

/-- The metric endpoint keeps BOTH the exact target factorization and the
allowed recovered-output gate. -/
theorem low_gated_zero_recovery : GlobalRadius lowPackage loss low_feasible=0 ↔
    LessMore.FactorsThrough lowPackage.q lowPackage.h ∧ AllOutputsAllowed lowPackage :=
  TDR_T3_metric_zero_recovery lowPackage metric low_feasible

/-- Actual expectation of the original fixed observable on the original low
source is recovered by the independently constructed finite exact factor. -/
theorem low_actual_trace_recovered (b : Bool) :
    (lowExactFactor.value (reachedMap lowPackage.q b) : ℝ)=
      (Matrix.trace ((lowSource b).matrix*O)).re := by
  change (lowReadout b : ℝ)=(Matrix.trace ((lowSource b).matrix*O)).re
  rw [low_trace_return]
  norm_cast

end SixBirdsBH.Interior.Surrogates
