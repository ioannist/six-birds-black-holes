import SixBirdsBH.Limits.AveragedIsland.Host
import SixBirdsBH.Prediction.RegularizedIsland.Clock

/-! UNCHECKED. Actual variable-clock Bayes rows, TV and genuine finite KL on
one retained schedule × emitting-clock host. No row-factorization premise. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Limits.AveragedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.EntropyConditional SixBirdsBH.Prediction.RegularizedIsland
open SixBirdsBH.Singularity.Crowding (TV)
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

def averagedPrediction (ρ : Density (Basis P×Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  predictiveLoss (averagedLaw (order:=order)) (averagedCurrent ρ) (averagedFuture ρ)
    (smoothedIslandKernel (n+1) refSize η hη hη1)

def averagedMisspecification (ρ : Density (Basis P×Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : ℝ≥0∞ :=
  misspecification (averagedLaw (order:=order)) (averagedCurrent ρ) (averagedFuture ρ)
    (smoothedIslandKernel (n+1) refSize η hη hη1)

def averagedRowTV (ρ : Density (Basis P×Basis E)) (refSize : ℕ) : ℝ :=
  ∑y,((averagedLaw (order:=order)).push (averagedCurrent ρ)).mass y*
    TV (((averagedLaw (order:=order)).conditional (averagedCurrent ρ) (averagedFuture ρ)) y)
      (FiniteLaw.point (islandNext refSize y))

theorem averaged_target_agreement (ρ : Density (Basis P×Basis E)) (refSize : ℕ) (h : OriginalHost order) :
    averagedNextValue ρ h=islandNext refSize (averagedCurrent ρ h) ↔
      (averagedNextValue ρ h).2=tropicalIndex (n+1) refSize (nextClock (emittingClock h.2)) := by
  rw [islandNext,if_neg (averaged_current_active ρ h)]
  change (nextClock (emittingClock h.2),(averagedNextValue ρ h).2)=
      (nextClock (emittingClock h.2),islandEntropy (n+1) refSize (emittingClock h.2)) ↔ _
  rw [island_target_emission _ _ _ h.2.isLt]
  simp only [Prod.mk.injEq,true_and]

theorem averaged_point_mismatch (ρ : Density (Basis P×Basis E)) (refSize : ℕ) :
    mismatchProbability (averagedLaw (order:=order)) (averagedFuture ρ) (islandNext refSize ∘ averagedCurrent ρ)=
      averagedMismatch (order:=order) ρ refSize := by
  change mismatchProbability (averagedLaw (order:=order))
    (fun h=>FiniteLaw.point (averagedNextValue ρ h)) (islandNext refSize ∘ averagedCurrent ρ)=_
  rw [point_mismatch_sum]
  unfold averagedMismatch eventMass
  apply Finset.sum_congr rfl
  intro h _
  have he:=averaged_target_agreement ρ refSize h
  by_cases hh:(averagedNextValue ρ h).2=tropicalIndex (n+1) refSize (nextClock (emittingClock h.2))
  · simp only [Function.comp_apply,if_pos (he.mpr hh),if_neg (not_not.mpr hh)]
  · have hn:averagedNextValue ρ h≠islandNext refSize (averagedCurrent ρ h) := fun h=>hh (he.mp h)
    simp only [Function.comp_apply,if_neg hn,if_pos hh]

theorem averaged_true_row_TV_identity (ρ : Density (Basis P×Basis E)) (refSize : ℕ) :
    averagedRowTV (order:=order) ρ refSize=averagedMismatch (order:=order) ρ refSize := by
  change (∑y,((averagedLaw (order:=order)).push (averagedCurrent ρ)).mass y*
    TV (((averagedLaw (order:=order)).conditional (averagedCurrent ρ) (averagedFuture ρ)) y)
      (FiniteLaw.point (islandNext refSize y)))=_
  simp_rw [TV_point]
  change mismatchProbability ((averagedLaw (order:=order)).push (averagedCurrent ρ))
    ((averagedLaw (order:=order)).conditional (averagedCurrent ρ) (averagedFuture ρ)) (islandNext refSize)=_
  rw [conditional_mismatchProbability,averaged_point_mismatch]

/-- Exact finite prediction and true conditional KL formulas; H is the
ACTUAL conditional Shannon entropy of this mixed-clock host, not zero. -/
def AveragedKLReturn (ρ : Density (Basis P×Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : Prop :=
  averagedPrediction (order:=order) ρ refSize η hη hη1≠∞ ∧
  averagedMisspecification (order:=order) ρ refSize η hη hη1≠∞ ∧
  (averagedPrediction (order:=order) ρ refSize η hη hη1).toReal=
    smoothedCrossEntropy (n+2) η (averagedMismatch (order:=order) ρ refSize) ∧
  (averagedMisspecification (order:=order) ρ refSize η hη hη1).toReal=
    smoothedCrossEntropy (n+2) η (averagedMismatch (order:=order) ρ refSize)-
      conditionalEntropy (averagedLaw (order:=order)) (averagedCurrent ρ) (averagedFuture ρ)

theorem averaged_actual_kl_return (ρ : Density (Basis P×Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : AveragedKLReturn (order:=order) ρ refSize η hη hη1 := by
  let μ:=averagedLaw (order:=order)
  let q:=averagedCurrent (order:=order) ρ
  let P:=averagedFuture (order:=order) ρ
  let K:=smoothedIslandKernel (n+1) refSize η hη hη1
  have hclock:∀h,0<μ.mass h→∀z,(P h).mass z≠0→z.1=nextClock (q h).1 :=
    fun h _ z hz=>averaged_future_clock ρ h z hz
  have hrows:∀y,0<(μ.push q).mass y→K y=
      clockRegularized (nextClock y.1) (islandEntropy (n+1) refSize y.1) η hη hη1 := by
    intro y hy
    have hn:y.1≠terminalClock (n+1) := μ.push_support q (fun y=>y.1≠terminalClock (n+1))
      (fun h _=>averaged_current_active ρ h) y hy
    exact if_neg hn
  have hK (h : OriginalHost order) : K (q h)=
      clockRegularized (nextClock (q h).1) (islandEntropy (n+1) refSize (q h).1) η hη hη1 :=
    if_neg (averaged_current_active ρ h)
  have hPred:averagedPrediction (order:=order) ρ refSize η hη hη1≠∞ := by
    apply (weightedKL_ne_top_iff _ _ _).mpr
    intro h hh z hzK
    by_contra hzP
    have hc:=hclock h hh z hzP
    change (K (q h)).mass z=0 at hzK
    rw [hK h,clockRegularized_mass,if_pos hc] at hzK
    exact (ne_of_gt (regularizedPoint_pos _ _ η hη hη1)) hzK
  have hMis:averagedMisspecification (order:=order) ρ refSize η hη hη1≠∞ :=
    clock_regularized_misspecification_ne_top μ q P K (fun y=>nextClock y.1)
      (fun y=>islandEntropy (n+1) refSize y.1) η hη hη1 hclock hrows
  have he (h : OriginalHost order) :
      (nextClock (q h).1,islandEntropy (n+1) refSize (q h).1)=islandNext refSize (q h) := by
    simp only [islandNext,q,if_neg (averaged_current_active ρ h)]
  have hm:mismatchProbability μ P (fun h=>(nextClock (q h).1,islandEntropy (n+1) refSize (q h).1))=
      averagedMismatch (order:=order) ρ refSize := by
    simp_rw [he]
    exact averaged_point_mismatch ρ refSize
  have hfMis:=clock_regularized_misspecification μ q P K (fun y=>nextClock y.1)
    (fun y=>islandEntropy (n+1) refSize y.1) η hη hη1 hclock hrows
  rw [hm] at hfMis
  have hr:∀h,0<μ.mass h→∀z,(P h).mass z≠0→(K (q h)).mass z=
      if z=(nextClock (q h).1,islandEntropy (n+1) refSize (q h).1)
      then 1-η+η/Fintype.card (EntropyGrid (n+1)) else η/Fintype.card (EntropyGrid (n+1)) := by
    intro h hh z hz
    rw [hK h]
    exact clockRegularized_two_level (P h) _ _ η hη hη1 (hclock h hh) z hz
  have hn:(0 : ℝ)<Fintype.card (EntropyGrid (n+1)) := by exact_mod_cast Fintype.card_pos
  have hfPred:=weightedKL_two_level_toReal μ P (fun h=>K (q h))
    (fun h=>(nextClock (q h).1,islandEntropy (n+1) refSize (q h).1))
    (η/Fintype.card (EntropyGrid (n+1))) (1-η+η/Fintype.card (EntropyGrid (n+1)))
    (div_pos hη hn) (add_pos (sub_pos.mpr hη1) (div_pos hη hn)) hr
  have hAvg:averageEntropy μ P=0 := by simp [averageEntropy,P,averagedFuture]
  rw [hm,hAvg,sub_zero,←mismatchCost_eq_neg_log _ Fintype.card_pos η hη] at hfPred
  refine ⟨hPred,hMis,?_,?_⟩
  · change (weightedKL μ P (fun h=>K (q h))).toReal=_
    rw [hfPred]
    simp only [Fintype.card_fin]
    unfold smoothedCrossEntropy matchCost
    ring
  · change (misspecification μ q P K).toReal=_
    rw [hfMis]
    simp only [Fintype.card_fin]
    unfold smoothedCrossEntropy
    ring

def AveragedOriginalBounds (ρ : Density (Basis P×Basis E)) (refSize : ℕ)
    (η : ℝ) (hη:0<η) (hη1:η<1) : Prop :=
  AveragedKLReturn (order:=order) ρ refSize η hη hη1 ∧
  averagedRowTV (order:=order) ρ refSize≤5/(3*(n+1 : ℕ)) ∧
  (averagedMisspecification (order:=order) ρ refSize η hη hη1).toReal≤
    (averagedPrediction (order:=order) ρ refSize η hη hη1).toReal ∧
  (averagedPrediction (order:=order) ρ refSize η hη hη1).toReal≤
    smoothedCrossEntropy (n+2) η (5/(3*(n+1 : ℕ)))

theorem averaged_source_bounds (ρ : Density (Basis P×Basis E)) (hρ:HasPureKet ρ)
    (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (η : ℝ) (hη:0<η) (hη1:η<1) : AveragedOriginalBounds (order:=order) ρ (Fintype.card E) η hη hη1 := by
  have h:=averaged_actual_kl_return (order:=order) ρ (Fintype.card E) η hη hη1
  have he:=averaged_source_mismatch (order:=order) ρ hρ hprep hq hp
  have hH:=conditionalEntropy_nonneg (averagedLaw (order:=order)) (averagedCurrent ρ) (averagedFuture ρ)
  have hg:=regularization_gap_pos (n+2) (by omega) η hη hη1
  refine ⟨h,?_,?_,?_⟩
  · rw [averaged_true_row_TV_identity]
    exact he
  · rw [h.2.2.1,h.2.2.2]
    linarith
  · rw [h.2.2.1]
    unfold smoothedCrossEntropy
    nlinarith

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem averaged_classical_bounds (d : D→Bool) (f : F→Bool) (η : ℝ) (hη:0<η) (hη1:η<1) :
    AveragedOriginalBounds (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0 η hη hη1 := by
  have h:=averaged_source_bounds (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) η hη hη1
  simpa only [Fintype.card_fin] using h

theorem averaged_quantum_bounds (f : F→Bool) (η : ℝ) (hη:0<η) (hη1:η<1) :
    AveragedOriginalBounds (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) η hη hη1 := by
  have hcard:Fintype.card D≤n+1 := by
    have h:Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact averaged_source_bounds (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) η hη hη1

#print axioms averaged_target_agreement
#print axioms averaged_point_mismatch
#print axioms averaged_true_row_TV_identity
#print axioms averaged_actual_kl_return
#print axioms averaged_source_bounds
#print axioms averaged_classical_bounds
#print axioms averaged_quantum_bounds
end SixBirdsBH.Limits.AveragedIsland
