import SixBirdsBH.Limits.AveragedIsland.Loss
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! UNCHECKED. Exact declared eta_N=1/N, N≥2, original finite average rate
and growing-family genuine KL/TV limits, without a common cross-size host. -/
noncomputable section
open scoped BigOperators ENNReal Topology
namespace SixBirdsBH.Limits.AveragedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.EntropyConditional SixBirdsBH.Prediction.RegularizedIsland
open SixBirdsBH.Singularity.Crowding (TV_nonneg)

def etaAtSize (N : ℕ) : ℝ := 1/N

theorem eta_size_valid (N : ℕ) (hN:2≤N) : 0<etaAtSize N ∧ etaAtSize N<1 := by
  have hn:(1 : ℝ)<N := by exact_mod_cast (show 1<N by omega)
  unfold etaAtSize
  constructor
  · positivity
  · exact (div_lt_one (by linarith)).mpr hn

theorem size_two_level_masses (N : ℕ) (hN:2≤N) :
    (1-etaAtSize N+etaAtSize N/(N+1 : ℕ)=(N : ℝ)/(N+1 : ℕ)) ∧
    (etaAtSize N/(N+1 : ℕ)=1/((N : ℝ)*(N+1 : ℕ))) ∧
    ((1-etaAtSize N+etaAtSize N/(N+1 : ℕ))/(etaAtSize N/(N+1 : ℕ))=(N : ℝ)^2) := by
  have hn:(N : ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hp:((N : ℝ)+1)≠0 := by positivity
  unfold etaAtSize
  push_cast
  constructor
  · field_simp <;> ring
  constructor
  · field_simp <;> ring
  · field_simp <;> ring

def rateEnvelope (N : ℕ) : ℝ := 1/N+(10*Real.log N)/(3*N)

theorem exact_size_average_cost (N : ℕ) (hN:2≤N) :
    smoothedCrossEntropy (N+1) (etaAtSize N) (5/(3*(N : ℝ)))=
      Real.log (1+1/(N : ℝ))+(10*Real.log N)/(3*N) := by
  have hv:=eta_size_valid N hN
  have hm:=size_two_level_masses N hN
  have hn:(N : ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hp:((N+1 : ℕ) : ℝ)≠0 := by positivity
  have hbase : -Real.log ((N : ℝ)/(N+1 : ℕ))=Real.log (1+1/(N : ℝ)) := by
    have he:1+1/(N : ℝ)=((N+1 : ℕ) : ℝ)/N := by push_cast;field_simp <;>ring
    rw [he,Real.log_div hn hp,Real.log_div hp hn]
    ring
  rw [smoothed_crossEntropy_log (N+1) (by omega) _ hv.1 hv.2 _ ,hm.2.2,hm.1,hbase,Real.log_pow]
  ring

theorem size_average_rate_bound (N : ℕ) (hN:2≤N) :
    smoothedCrossEntropy (N+1) (etaAtSize N) (5/(3*(N : ℝ)))≤rateEnvelope N := by
  rw [exact_size_average_cost N hN]
  have hn:(0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h:=Real.log_le_sub_one_of_pos (show (0 : ℝ)<1+1/(N : ℝ) by positivity)
  unfold rateEnvelope
  linarith

theorem rate_envelope_tends_zero (N : ℕ→ℕ) (hN:Tendsto N atTop atTop) :
    Tendsto (fun j=>rateEnvelope (N j)) atTop (𝓝 0) := by
  have hr:Tendsto (fun j=>(N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hi:=tendsto_inv_atTop_zero.comp hr
  have hl:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
  have ht:Tendsto (fun j=>(N j : ℝ)⁻¹+(10/3 : ℝ)*(Real.log (N j)/(N j))) atTop (𝓝 (0+(10/3)*0)) :=
    hi.add (tendsto_const_nhds.mul hl)
  convert ht using 1 <;> simp only [rateEnvelope,zero_add,mul_zero,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem inverse_size_average_tends_zero (N : ℕ→ℕ) (hN:Tendsto N atTop atTop) :
    Tendsto (fun j=>(5 : ℝ)/(3*(N j : ℝ))) atTop (𝓝 0) := by
  have hi:=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN : Tendsto (fun j=>(N j : ℝ)) atTop atTop)
  have ht:Tendsto (fun j=>(5/3 : ℝ)*(N j : ℝ)⁻¹) atTop (𝓝 ((5/3)*0)) := tendsto_const_nhds.mul hi
  convert ht using 1 <;> simp only [mul_zero,div_eq_mul_inv,mul_inv_rev] <;> ring

/-- Analytic intermediate only; final original-family wrappers below EARN
all finite source bounds from averaged_classical/quantum_bounds. -/
theorem finite_rate_family_limit (N : ℕ→ℕ) (hN:Tendsto N atTop atTop)
    (P Q : ℕ→ℝ≥0∞) (V : ℕ→ℝ)
    (hFinite:∀j,P j≠∞ ∧ Q j≠∞)
    (hQ:∀j,(Q j).toReal≤rateEnvelope (N j))
    (hP:∀j,(P j).toReal≤rateEnvelope (N j))
    (hV0:∀j,0≤V j) (hV:∀j,V j≤5/(3*(N j : ℝ))) :
    (∀j,P j≠∞ ∧ Q j≠∞) ∧
    Tendsto (fun j=>(P j).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j=>(Q j).toReal) atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) := by
  have hp:=squeeze_zero (fun j=>ENNReal.toReal_nonneg) hP (rate_envelope_tends_zero N hN)
  have hq:=squeeze_zero (fun j=>ENNReal.toReal_nonneg) hQ (rate_envelope_tends_zero N hN)
  exact ⟨hFinite,hp,hq,squeeze_zero hV0 hV (inverse_size_average_tends_zero N hN)⟩

private theorem row_TV_nonnegative {P E : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] [DecidableEq E] {n : ℕ} (order : P≃Fin (n+1))
    (ρ : Density (Basis P×Basis E)) (q : ℕ) :
    0≤averagedRowTV (order:=order) ρ q := by
  unfold averagedRowTV
  exact Finset.sum_nonneg (fun y _=>mul_nonneg
    (((averagedLaw (order:=order)).push (averagedCurrent ρ)).nonneg y) (TV_nonneg _ _))

/- Returned finite-size bounds on the named original source, rather than an
assumed probability estimate. Both genuine extended KL quantities are finite. -/
section FiniteSource
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ}
  (physicalOrder : ClassicalWires D F Z≃Fin (n+2))

def OriginalRateReturn {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Density (Basis (ClassicalWires D F Z)×Basis E)) (q : ℕ) : Prop :=
  let η:=etaAtSize (n+2)
  let hη:=eta_size_valid (n+2) (by omega)
  averagedPrediction (order:=physicalOrder) ρ q η hη.1 hη.2≠∞ ∧
  averagedMisspecification (order:=physicalOrder) ρ q η hη.1 hη.2≠∞ ∧
  averagedRowTV (order:=physicalOrder) ρ q≤5/(3*(n+2 : ℕ)) ∧
  (averagedPrediction (order:=physicalOrder) ρ q η hη.1 hη.2).toReal≤rateEnvelope (n+2) ∧
  (averagedMisspecification (order:=physicalOrder) ρ q η hη.1 hη.2).toReal≤rateEnvelope (n+2)

theorem original_classical_average_rate (d : D→Bool) (f : F→Bool) :
    OriginalRateReturn physicalOrder (classicalScheduleInitial (Z:=Z) d f) 0 := by
  have h:=averaged_classical_bounds (physicalOrder:=physicalOrder) d f (etaAtSize (n+2))
    (eta_size_valid (n+2) (by omega)).1 (eta_size_valid (n+2) (by omega)).2
  have hr:=h.2.2.2.trans (size_average_rate_bound (n+2) (by omega))
  exact ⟨h.1.1,h.1.2.1,h.2.1,hr,h.2.2.1.trans hr⟩

theorem original_quantum_average_rate (f : F→Bool) :
    OriginalRateReturn physicalOrder (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) := by
  have h:=averaged_quantum_bounds (physicalOrder:=physicalOrder) f (etaAtSize (n+2))
    (eta_size_valid (n+2) (by omega)).1 (eta_size_valid (n+2) (by omega)).2
  have hr:=h.2.2.2.trans (size_average_rate_bound (n+2) (by omega))
  exact ⟨h.1.1,h.1.2.1,h.2.1,hr,h.2.2.1.trans hr⟩
end FiniteSource

universe u
variable {D F Z : ℕ→Type u} [∀j,Fintype (D j)] [∀j,DecidableEq (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)] [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} (order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+2))

theorem original_classical_average_convergence (d : ∀j,D j→Bool) (f : ∀j,F j→Bool)
    (hN:Tendsto (fun j=>n j+2) atTop atTop) :
    let ρ:=fun j=>classicalScheduleInitial (Z:=Z j) (d j) (f j)
    let η:=fun j=>etaAtSize (n j+2)
    let P:=fun j=>averagedPrediction (order:=order j) (ρ j) 0 (η j)
      (eta_size_valid (n j+2) (by omega)).1 (eta_size_valid (n j+2) (by omega)).2
    let Q:=fun j=>averagedMisspecification (order:=order j) (ρ j) 0 (η j)
      (eta_size_valid (n j+2) (by omega)).1 (eta_size_valid (n j+2) (by omega)).2
    (∀j,P j≠∞ ∧ Q j≠∞) ∧ Tendsto (fun j=>(P j).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j=>(Q j).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j=>averagedRowTV (order:=order j) (ρ j) 0) atTop (𝓝 0) := by
  dsimp only
  apply finite_rate_family_limit (fun j=>n j+2) hN
  · intro j
    have h:=original_classical_average_rate (order j) (d j) (f j)
    exact ⟨h.1,h.2.1⟩
  · intro j
    exact (original_classical_average_rate (order j) (d j) (f j)).2.2.2.2
  · intro j
    exact (original_classical_average_rate (order j) (d j) (f j)).2.2.2.1
  · intro j
    exact row_TV_nonnegative (order j) (classicalScheduleInitial (Z:=Z j) (d j) (f j)) 0
  · intro j
    exact (original_classical_average_rate (order j) (d j) (f j)).2.2.1

theorem original_quantum_average_convergence (f : ∀j,F j→Bool)
    (hN:Tendsto (fun j=>n j+2) atTop atTop) :
    let ρ:=fun j=>quantumScheduleInitial (D:=D j) (Z:=Z j) (f j)
    let η:=fun j=>etaAtSize (n j+2)
    let P:=fun j=>averagedPrediction (order:=order j) (ρ j) (Fintype.card (D j)) (η j)
      (eta_size_valid (n j+2) (by omega)).1 (eta_size_valid (n j+2) (by omega)).2
    let Q:=fun j=>averagedMisspecification (order:=order j) (ρ j) (Fintype.card (D j)) (η j)
      (eta_size_valid (n j+2) (by omega)).1 (eta_size_valid (n j+2) (by omega)).2
    (∀j,P j≠∞ ∧ Q j≠∞) ∧ Tendsto (fun j=>(P j).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j=>(Q j).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j=>averagedRowTV (order:=order j) (ρ j) (Fintype.card (D j))) atTop (𝓝 0) := by
  dsimp only
  apply finite_rate_family_limit (fun j=>n j+2) hN
  · intro j
    have h:=original_quantum_average_rate (order j) (f j)
    exact ⟨h.1,h.2.1⟩
  · intro j
    exact (original_quantum_average_rate (order j) (f j)).2.2.2.2
  · intro j
    exact (original_quantum_average_rate (order j) (f j)).2.2.2.1
  · intro j
    exact row_TV_nonnegative (order j) (quantumScheduleInitial (D:=D j) (Z:=Z j) (f j)) (Fintype.card (D j))
  · intro j
    exact (original_quantum_average_rate (order j) (f j)).2.2.1

#print axioms eta_size_valid
#print axioms size_two_level_masses
#print axioms exact_size_average_cost
#print axioms size_average_rate_bound
#print axioms rate_envelope_tends_zero
#print axioms inverse_size_average_tends_zero
#print axioms finite_rate_family_limit
#print axioms original_classical_average_rate
#print axioms original_quantum_average_rate
#print axioms original_classical_average_convergence
#print axioms original_quantum_average_convergence
end SixBirdsBH.Limits.AveragedIsland
