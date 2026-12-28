import SixBirdsBH.Prediction.RegularizedIsland.Source
import SixBirdsBH.Prediction.RegularizedIsland.Clock

/-! UNCHECKED. Final ORIGINAL clocked entropy prediction under the literal
smoothed island kernel, on the same hidden retained-uniform-schedule law. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.RegularizedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.EntropyConditional
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

def originalClockPrediction (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  clockPrediction (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
    (originalReadout (order:=order) ρ (nextClock t)) t refSize η hη hη1

def originalClockMisspecification (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  clockMisspecification (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
    (originalReadout (order:=order) ρ (nextClock t)) t refSize η hη hη1

/-- All objects are actual computed laws/kernels, not source-interface fields.
The conditional Shannon term is retained in ClockKLReturn, not set to zero. -/
def OriginalClockBounds (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : Prop :=
  ClockKLReturn (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
    (originalReadout (order:=order) ρ (nextClock t)) t refSize η hη hη1 ∧
  (originalClockMisspecification (order:=order) ρ refSize t η hη hη1).toReal≤
    (originalClockPrediction (order:=order) ρ refSize t η hη hη1).toReal ∧
  (originalClockPrediction (order:=order) ρ refSize t η hη hη1).toReal≤
    smoothedCrossEntropy (n+2) η (errorLevel (n+1) refSize (nextClock t))

theorem original_source_clock_bounds (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalClockBounds (order:=order) ρ (Fintype.card E) t η hη hη1 := by
  have h := clock_emission_kl_return (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t)) t ht (Fintype.card E) η hη hη1
  have he := original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock t)
  have hH := conditionalEntropy_nonneg (scheduleLaw (order:=order))
    (taggedCurrent t (originalReadout (order:=order) ρ t)) (taggedFuture t (originalReadout (order:=order) ρ (nextClock t)))
  have hg := regularization_gap_pos (n+2) (by omega) η hη hη1
  refine ⟨h,?_,?_⟩
  · change (clockMisspecification _ _ _ _ _ _ _ _).toReal≤(clockPrediction _ _ _ _ _ _ _ _).toReal
    rw [h.2.2.1,h.2.2.2]
    linarith
  · change (clockPrediction _ _ _ _ _ _ _ _).toReal≤_
    rw [h.2.2.1]
    unfold smoothedCrossEntropy
    change eventMass (scheduleLaw (order:=order)) (fun x=>
      originalReadout (order:=order) ρ (nextClock t) x≠tropicalIndex (n+1) (Fintype.card E) (nextClock t))≤_ at he
    dsimp only [errorLevel]
    nlinarith

theorem original_source_clock_margin (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (L : ℕ)
    (hL:L≤Nat.dist (2*(nextClock t).val) (n+1+Fintype.card E))
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    (originalClockMisspecification (order:=order) ρ (Fintype.card E) t η hη hη1).toReal≤
      smoothedCrossEntropy (n+2) η ((1/2 : ℝ)^L) ∧
    (originalClockPrediction (order:=order) ρ (Fintype.card E) t η hη hη1).toReal≤
      smoothedCrossEntropy (n+2) η ((1/2 : ℝ)^L) := by
  have h := original_source_clock_bounds (order:=order) ρ hρ hprep hq hp t ht η hη hη1
  have he : errorLevel (n+1) (Fintype.card E) (nextClock t)≤(1/2 : ℝ)^L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
  have hg := regularization_gap_pos (n+2) (by omega) η hη hη1
  have hcost : smoothedCrossEntropy (n+2) η (errorLevel (n+1) (Fintype.card E) (nextClock t))≤
      smoothedCrossEntropy (n+2) η ((1/2 : ℝ)^L) := by unfold smoothedCrossEntropy;nlinarith
  exact ⟨h.2.1.trans (h.2.2.trans hcost),h.2.2.trans hcost⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_clock_bounds (d : D→Bool) (f : F→Bool)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalClockBounds (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0 t η hη hη1 := by
  have h := original_source_clock_bounds (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t ht η hη hη1
  simpa only [Fintype.card_fin] using h

theorem original_quantum_clock_bounds (f : F→Bool) (t : EvaporationClock (n+1)) (ht:t.val<n+1)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalClockBounds (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) t η hη hη1 := by
  have hcard:Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_source_clock_bounds (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) t ht η hη hη1

#print axioms original_source_clock_bounds
#print axioms original_source_clock_margin
#print axioms original_classical_clock_bounds
#print axioms original_quantum_clock_bounds
end SixBirdsBH.Prediction.RegularizedIsland
