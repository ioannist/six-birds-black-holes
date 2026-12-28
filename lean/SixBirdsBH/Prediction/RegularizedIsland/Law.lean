import SixBirdsBH.Prediction.EntropyConditional.Island
import SixBirdsBH.Information.RegularizedMargins
import SixBirdsBH.Information.PointMismatch

/-! UNCHECKED. Existing genuine KL formulas returned to deterministic next
readouts, including the positive baseline and conditional entropy in nats. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.RegularizedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsBH.Information SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Prediction.EntropyConditional
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- This is an upper-bound expression, NOT a new definition of KL loss. -/
def smoothedCrossEntropy (M : ℕ) (η p : ℝ) : ℝ :=
  matchCost M η+p*(mismatchCost M η-matchCost M η)

theorem smoothed_crossEntropy_log (M : ℕ) (hM:0<M) (η : ℝ) (hη:0<η) (hη1:η<1) (p : ℝ) :
    smoothedCrossEntropy M η p=
      -Real.log (1-η+η/M)+p*Real.log ((1-η+η/M)/(η/M)) := by
  rw [smoothedCrossEntropy,regularization_gap M hM η hη hη1]
  rfl

theorem point_mismatch_event (μ : FiniteLaw X) (r : X→Z) (b : Z) :
    mismatchProbability μ (fun x=>FiniteLaw.point (r x)) (fun _=>b)=
      eventMass μ (fun x=>r x≠b) := by
  rw [point_mismatch_sum]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:r x=b <;> simp [hx]

theorem regularized_predictive_finite (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)≠∞ := by
  apply (weightedKL_ne_top_iff _ _ _).mpr
  intro x _
  exact regularizedPoint_supported _ _ _ _ _

theorem regularized_conditional_finite (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    misspecification μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)≠∞ := by
  apply (weightedKL_ne_top_iff _ _ _).mpr
  intro y _
  exact regularizedPoint_supported _ _ _ _ _

theorem regularized_predictive_formula (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    (predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal=
      smoothedCrossEntropy (Fintype.card Z) η (eventMass μ (fun x=>r x≠b)) := by
  have h := weighted_regularized_formula μ (fun x=>FiniteLaw.point (r x)) (fun _=>b) η hη hη1
  rw [point_mismatch_event] at h
  simp only [averageEntropy,FiniteLaw.entropy_point,mul_zero,Finset.sum_const_zero,sub_zero] at h
  change (predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal=_ at h
  rw [h,smoothedCrossEntropy]
  ring

theorem regularized_conditional_formula (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    (misspecification μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal=
      smoothedCrossEntropy (Fintype.card Z) η (eventMass μ (fun x=>r x≠b))-
        conditionalEntropy μ q (fun x=>FiniteLaw.point (r x)) := by
  have h := regularized_misspecification_formula μ q (fun x=>FiniteLaw.point (r x)) (fun _=>b) η hη hη1
  change (misspecification μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal=
    mismatchProbability μ (fun x=>FiniteLaw.point (r x)) (fun _=>b)*mismatchCost (Fintype.card Z) η+
    (1-mismatchProbability μ (fun x=>FiniteLaw.point (r x)) (fun _=>b))*matchCost (Fintype.card Z) η-
    conditionalEntropy μ q (fun x=>FiniteLaw.point (r x)) at h
  rw [point_mismatch_event] at h
  rw [h,smoothedCrossEntropy]
  ring

theorem regularized_loss_upper (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) (e : ℝ) (he:eventMass μ (fun x=>r x≠b)≤e) :
    (misspecification μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal≤
      (predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal ∧
    (predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>regularizedPoint b η hη hη1)).toReal≤
      smoothedCrossEntropy (Fintype.card Z) η e := by
  rw [regularized_conditional_formula,regularized_predictive_formula]
  have hH := conditionalEntropy_nonneg μ q (fun x=>FiniteLaw.point (r x))
  have hg := regularization_gap_pos (Fintype.card Z) Fintype.card_pos η hη hη1
  constructor
  · linarith
  · unfold smoothedCrossEntropy
    nlinarith

#print axioms smoothed_crossEntropy_log
#print axioms point_mismatch_event
#print axioms regularized_predictive_finite
#print axioms regularized_conditional_finite
#print axioms regularized_predictive_formula
#print axioms regularized_conditional_formula
#print axioms regularized_loss_upper
end SixBirdsBH.Prediction.RegularizedIsland
