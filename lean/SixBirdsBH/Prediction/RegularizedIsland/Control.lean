import SixBirdsBH.Prediction.RegularizedIsland.Original

/-! UNCHECKED. Baseline, one-point alphabet, unsmoothed support loss, and
literal absorbing terminal controls. No asymptotic smoothing claim. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.RegularizedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

theorem matching_baseline_retained (μ : FiniteLaw X) (q : X→Y) (b : Z)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    (predictiveLoss μ q (fun _=>FiniteLaw.point b) (fun _=>regularizedPoint b η hη hη1)).toReal=
      matchCost (Fintype.card Z) η := by
  rw [regularized_predictive_formula]
  have hz:eventMass μ (fun _ : X=>b≠b)=0 := by simp [eventMass]
  rw [hz,smoothedCrossEntropy,zero_mul,add_zero]

theorem matching_baseline_positive (μ : FiniteLaw X) (q : X→Y) (b : Z)
    (hZ:1<Fintype.card Z) (η : ℝ) (hη:0<η) (hη1:η<1) :
    0<(predictiveLoss μ q (fun _=>FiniteLaw.point b) (fun _=>regularizedPoint b η hη hη1)).toReal := by
  rw [matching_baseline_retained]
  exact regularization_baseline_pos _ hZ _ hη hη1

theorem one_entropy_value_smoothing (η : ℝ) (hη:0<η) (hη1:η<1) :
    regularizedPoint (0 : EntropyGrid 0) η hη hη1=FiniteLaw.point 0 :=
  zero_entropy_grid_law _

theorem exact_point_support_loss (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z) :
    predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>FiniteLaw.point b)=∞ ↔
      0<eventMass μ (fun x=>r x≠b) := by
  have h:=point_prediction_top_iff μ q r (fun _=>b)
  change predictiveLoss μ q (fun x=>FiniteLaw.point (r x)) (fun _=>FiniteLaw.point b)=∞ ↔
    0 < mismatchProbability μ (fun x=>FiniteLaw.point (r x)) (fun _=>b) at h
  rw [point_mismatch_event] at h
  exact h

variable {N : ℕ}

theorem clock_terminal_losses (μ : FiniteLaw X) (current : X→EntropyGrid N) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    clockPrediction μ current current (terminalClock N) refSize η hη hη1=0 ∧
    clockMisspecification μ current current (terminalClock N) refSize η hη hη1=0 := by
  have hp:clockPrediction μ current current (terminalClock N) refSize η hη hη1=0 := by
    simp only [clockPrediction,predictiveLoss,taggedCurrent,taggedFuture,nextClock_terminal,
      smoothed_island_terminal,weightedKL,kl_self,mul_zero,Finset.sum_const_zero]
  have hd:=markov_kl_decomposition μ (taggedCurrent (terminalClock N) current)
    (taggedFuture (terminalClock N) current) (smoothedIslandKernel N refSize η hη hη1)
  change clockPrediction μ current current (terminalClock N) refSize η hη hη1=
    intrinsicDeficit μ (taggedCurrent (terminalClock N) current) (taggedFuture (terminalClock N) current)+
      clockMisspecification μ current current (terminalClock N) refSize η hη hη1 at hd
  rw [hp] at hd
  exact ⟨hp,(add_eq_zero.mp hd.symm).2⟩

theorem zero_physical_clock_losses (μ : FiniteLaw X) (current next : X→EntropyGrid 0) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    clockPrediction μ current next (terminalClock 0) refSize η hη hη1=0 ∧
    clockMisspecification μ current next (terminalClock 0) refSize η hη hη1=0 := by
  have he:next=current := by
    funext x
    apply Fin.ext
    have h1: (next x).val<1 := (next x).isLt
    have h2: (current x).val<1 := (current x).isLt
    omega
  rw [he]
  exact clock_terminal_losses _ _ _ _ _ _

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

/-- Original nextClock really absorbs. No source purity or scrambling draw
is needed for this terminal law; the entropy-only emitting score is not used. -/
theorem original_clock_terminal_losses (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    originalClockPrediction (order:=order) ρ refSize (terminalClock (n+1)) η hη hη1=0 ∧
    originalClockMisspecification (order:=order) ρ refSize (terminalClock (n+1)) η hη hη1=0 := by
  unfold originalClockPrediction originalClockMisspecification
  rw [nextClock_terminal]
  exact clock_terminal_losses _ _ _ _ _ _

#print axioms matching_baseline_retained
#print axioms matching_baseline_positive
#print axioms one_entropy_value_smoothing
#print axioms exact_point_support_loss
#print axioms clock_terminal_losses
#print axioms zero_physical_clock_losses
#print axioms original_clock_terminal_losses
end SixBirdsBH.Prediction.RegularizedIsland
