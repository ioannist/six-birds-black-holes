import SixBirdsBH.Information.RegularizedMargins
import SixBirdsBH.Limits.PurityProfileBound

/-!
Quantitative original-readout hiddenness bounds. The comparison kernel below
is used only to bound the ORIGINAL conditional entropy; neither the source law,
the entropy grid, nor the actual Bayes rows are replaced. Bad catalogue mass
is averaged before Markov's inequality, so no catalogue-size union is hidden.
All logarithms and the deficit in this file use natural-log units.
-/

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.FiniteMagnitude

open SixBirdsBH.Information PurityProfileBound

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Actual original-law mass of a next readout different from its target. -/
def readoutError (μ : FiniteLaw X) (next : X → Z) (a : Z) : ℝ :=
  mismatchProbability μ (fun x => FiniteLaw.point (next x)) (fun _ => a)

theorem readoutError_event (μ : FiniteLaw X) (next : X → Z) (a : Z) :
    readoutError μ next a = eventMass μ (fun x => next x ≠ a) := by
  classical
  unfold readoutError mismatchProbability eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a = next x <;> simp [FiniteLaw.point, h, eq_comm]

theorem readoutError_bounds (μ : FiniteLaw X) (next : X → Z) (a : Z) :
    0 ≤ readoutError μ next a ∧ readoutError μ next a ≤ 1 :=
  mismatchProbability_bounds μ _ _

/-- A constant-row regularized comparison bounds the actual conditional
entropy, with its nonzero matching baseline retained. This is an upper bound
on hiddenness, not a change to its definition or a lower-bound tolerance. -/
theorem conditionalEntropy_le_error_cost (μ : FiniteLaw X) (current : X → Y)
    (next : X → Z) (a : Z) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    conditionalEntropy μ current (fun x => FiniteLaw.point (next x)) ≤
      matchCost (Fintype.card Z) η + readoutError μ next a *
        (mismatchCost (Fintype.card Z) η - matchCost (Fintype.card Z) η) := by
  have h := regularized_misspecification_formula μ current
    (fun x => FiniteLaw.point (next x)) (fun _ => a) η hη hη1
  have hn := ENNReal.toReal_nonneg (a := misspecification μ current
    (fun x => FiniteLaw.point (next x)) (fun _ => regularizedPoint a η hη hη1))
  rw [h] at hn
  change 0 ≤ readoutError μ next a * mismatchCost (Fintype.card Z) η +
    (1 - readoutError μ next a) * matchCost (Fintype.card Z) η -
      conditionalEntropy μ current (fun x => FiniteLaw.point (next x)) at hn
  nlinarith

theorem conditionalEntropy_le_error_bound (μ : FiniteLaw X) (current : X → Y)
    (next : X → Z) (a : Z) (η e : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (he : readoutError μ next a ≤ e) :
    conditionalEntropy μ current (fun x => FiniteLaw.point (next x)) ≤
      matchCost (Fintype.card Z) η + e *
        (mismatchCost (Fintype.card Z) η - matchCost (Fintype.card Z) η) := by
  have hg := regularization_gap_pos (Fintype.card Z) Fintype.card_pos η hη hη1
  have hb := conditionalEntropy_le_error_cost μ current next a η hη hη1
  have hm := mul_le_mul_of_nonneg_right he hg.le
  linarith

/-- The same numerical upper bound controls the original extended-real CD. -/
theorem intrinsicDeficit_le_error_bound (μ : FiniteLaw X) (current : X → Y)
    (next : X → Z) (a : Z) (η e : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (he : readoutError μ next a ≤ e) :
    intrinsicDeficit μ current (fun x => FiniteLaw.point (next x)) ≤
      ENNReal.ofReal (matchCost (Fintype.card Z) η + e *
        (mismatchCost (Fintype.card Z) η - matchCost (Fintype.card Z) η)) := by
  rw [deterministic_deficit_eq_entropy]
  exact ENNReal.ofReal_le_ofReal
    (conditionalEntropy_le_error_bound μ current next a η e hη hη1 he)

section SameSourceCatalogue

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Tonelli for actual bad catalogue MASS, rather than a union over members. -/
theorem mean_readoutError (μ : FiniteLaw X) (ν : FiniteLaw S)
    (readout : S → X → Z) (a : Z) :
    (∑ s, ν.mass s * readoutError μ (readout s) a) =
      ∑ x, μ.mass x * eventMass ν (fun s => readout s x ≠ a) := by
  classical
  simp_rw [readoutError_event]
  unfold eventMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : readout s x ≠ a <;> simp [h, mul_comm]

theorem mean_readoutError_le (μ : FiniteLaw X) (ν : FiniteLaw S)
    (readout : S → X → Z) (a : Z) (e : ℝ)
    (hsource : ∀ x, eventMass ν (fun s => readout s x ≠ a) ≤ e) :
    (∑ s, ν.mass s * readoutError μ (readout s) a) ≤ e := by
  rw [mean_readoutError]
  calc
    _ ≤ ∑ x, μ.mass x * e :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hsource x) (μ.nonneg x))
    _ = e := by rw [← Finset.sum_mul, μ.total, one_mul]

/-- All clocks use the SAME source s. The cost is a union over clocks only;
the catalogue can be exponentially large without entering the prefactor. -/
theorem source_uniform_error_tail (μ : FiniteLaw X) (ν : FiniteLaw S)
    (readout : T → S → X → Z) (target : T → Z) (e : T → ℝ)
    (hsource : ∀ t x, eventMass ν (fun s => readout t s x ≠ target t) ≤ e t)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    eventMass ν (fun s => ∃ t, threshold ≤ readoutError μ (readout t s) (target t)) ≤
      (∑ t, e t) / threshold := by
  exact finite_union_markov ν
    (fun s t => readoutError μ (readout t s) (target t)) e
    (fun s t => (readoutError_bounds μ (readout t s) (target t)).1)
    (fun t => mean_readoutError_le μ ν (readout t) (target t) (e t) (hsource t))
    threshold hthreshold

end SameSourceCatalogue

#print axioms readoutError_event
#print axioms readoutError_bounds
#print axioms conditionalEntropy_le_error_cost
#print axioms conditionalEntropy_le_error_bound
#print axioms intrinsicDeficit_le_error_bound
#print axioms mean_readoutError
#print axioms mean_readoutError_le
#print axioms source_uniform_error_tail

end SixBirdsBH.Limits.Hiddenness.FiniteMagnitude
