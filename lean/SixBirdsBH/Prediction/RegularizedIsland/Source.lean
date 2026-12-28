import SixBirdsBH.Prediction.RegularizedIsland.Law

/-! UNCHECKED. Genuine finite original predictive/conditional KL on the same
hidden retained schedule, with actual P183 probability applicability earned. -/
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

def entropyEmissionPrediction (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  predictiveLoss (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
    (fun x=>FiniteLaw.point (originalReadout (order:=order) ρ (nextClock t) x))
    (fun _=>regularizedPoint (tropicalIndex (n+1) refSize (nextClock t)) η hη hη1)

def entropyEmissionMisspecification (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  misspecification (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
    (fun x=>FiniteLaw.point (originalReadout (order:=order) ρ (nextClock t) x))
    (fun _=>regularizedPoint (tropicalIndex (n+1) refSize (nextClock t)) η hη hη1)

def entropyNextMismatch (ρ : Density (Basis P × Basis E)) (refSize : ℕ) (t : EvaporationClock (n+1)) : ℝ :=
  eventMass (scheduleLaw (order:=order)) (fun x=>originalReadout (order:=order) ρ (nextClock t) x≠
    tropicalIndex (n+1) refSize (nextClock t))

def OriginalEmissionKL (ρ : Density (Basis P × Basis E)) (refSize : ℕ)
    (t : EvaporationClock (n+1)) (η : ℝ) (hη:0<η) (hη1:η<1) : Prop :=
  entropyEmissionPrediction (order:=order) ρ refSize t η hη hη1≠∞ ∧
  entropyEmissionMisspecification (order:=order) ρ refSize t η hη hη1≠∞ ∧
  (entropyEmissionPrediction (order:=order) ρ refSize t η hη hη1).toReal=
    smoothedCrossEntropy (n+2) η (entropyNextMismatch (order:=order) ρ refSize t) ∧
  (entropyEmissionMisspecification (order:=order) ρ refSize t η hη hη1).toReal=
    smoothedCrossEntropy (n+2) η (entropyNextMismatch (order:=order) ρ refSize t)-
    conditionalEntropy (scheduleLaw (order:=order)) (originalReadout (order:=order) ρ t)
      (fun x=>FiniteLaw.point (originalReadout (order:=order) ρ (nextClock t) x)) ∧
  (entropyEmissionMisspecification (order:=order) ρ refSize t η hη hη1).toReal≤
    (entropyEmissionPrediction (order:=order) ρ refSize t η hη hη1).toReal ∧
  (entropyEmissionPrediction (order:=order) ρ refSize t η hη hη1).toReal≤
    smoothedCrossEntropy (n+2) η (errorLevel (n+1) refSize (nextClock t))

/-- Fixed alphabet is Fin(N+1), of cardinality N+1=n+2. All source and
mismatch conditions are constructed; none is a caller-supplied error field. -/
theorem original_source_entropy_emission (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalEmissionKL (order:=order) ρ (Fintype.card E) t η hη hη1 := by
  have he := original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock t)
  have hf := regularized_predictive_formula (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
    (tropicalIndex (n+1) (Fintype.card E) (nextClock t)) η hη hη1
  have hm := regularized_conditional_formula (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
    (tropicalIndex (n+1) (Fintype.card E) (nextClock t)) η hη hη1
  have hu := regularized_loss_upper (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
    (tropicalIndex (n+1) (Fintype.card E) (nextClock t)) η hη hη1 _ he
  refine ⟨regularized_predictive_finite _ _ _ _ _ _ _,regularized_conditional_finite _ _ _ _ _ _ _,?_,?_,hu.1,?_⟩
  · simpa only [Fintype.card_fin] using hf
  · simpa only [Fintype.card_fin] using hm
  · simpa only [Fintype.card_fin] using hu.2

theorem original_source_entropy_margin (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (L : ℕ)
    (hL:L≤Nat.dist (2*(nextClock t).val) (n+1+Fintype.card E))
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    (entropyEmissionMisspecification (order:=order) ρ (Fintype.card E) t η hη hη1).toReal≤
      smoothedCrossEntropy (n+2) η ((1/2 : ℝ)^L) ∧
    (entropyEmissionPrediction (order:=order) ρ (Fintype.card E) t η hη hη1).toReal≤
      smoothedCrossEntropy (n+2) η ((1/2 : ℝ)^L) := by
  have he := (original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock t)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL)
  have hu := regularized_loss_upper (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
    (tropicalIndex (n+1) (Fintype.card E) (nextClock t)) η hη hη1 _ he
  exact ⟨by simpa only [Fintype.card_fin] using hu.1.trans hu.2,
    by simpa only [Fintype.card_fin] using hu.2⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_entropy_emission (d : D→Bool) (f : F→Bool)
    (t : EvaporationClock (n+1)) (ht:t.val<n+1) (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalEmissionKL (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0 t η hη hη1 := by
  have h := original_source_entropy_emission (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t ht η hη hη1
  simpa only [Fintype.card_fin] using h

theorem original_quantum_entropy_emission (f : F→Bool) (t : EvaporationClock (n+1)) (ht:t.val<n+1)
    (η : ℝ) (hη:0<η) (hη1:η<1) :
    OriginalEmissionKL (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) t η hη hη1 := by
  have hcard:Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_source_entropy_emission (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) t ht η hη hη1

#print axioms original_source_entropy_emission
#print axioms original_source_entropy_margin
#print axioms original_classical_entropy_emission
#print axioms original_quantum_entropy_emission
end SixBirdsBH.Prediction.RegularizedIsland
