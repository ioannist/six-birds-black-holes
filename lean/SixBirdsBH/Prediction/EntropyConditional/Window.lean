import SixBirdsBH.Prediction.EntropyConditional.Return

/-! UNCHECKED. Quantitative off-critical-window conditional-row bounds for
actual original sources. Rare supported rows retain their mass denominator. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Prediction.EntropyConditional
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Singularity.Crowding (TV)
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

def WindowRowComparison (ρ : Density (Basis P × Basis E)) (q : ℕ)
    (t : EvaporationClock (n+1)) (Lc Ln : ℕ) : Prop :=
  ((∑s,(originalCurrentLaw (order:=order) ρ t).mass s*
    TV (originalNextRow (order:=order) ρ t s) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t))))≤(1/2 : ℝ)^Ln) ∧
  (eventMass (originalCurrentLaw (order:=order) ρ t) (fun s=>s≠tropicalIndex (n+1) q t)≤(1/2 : ℝ)^Lc) ∧
  (1-(1/2 : ℝ)^Lc≤(originalCurrentLaw (order:=order) ρ t).mass (tropicalIndex (n+1) q t)) ∧
  (0<(originalCurrentLaw (order:=order) ρ t).mass (tropicalIndex (n+1) q t)) ∧
  (TV (originalNextRow (order:=order) ρ t (tropicalIndex (n+1) q t)) (FiniteLaw.point (tropicalIndex (n+1) q (nextClock t)))≤
    min 1 ((1/2 : ℝ)^Ln/(1-(1/2 : ℝ)^Lc)))

theorem original_source_window_rows (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) (Lc Ln : ℕ) (hLc:0<Lc)
    (hc:Lc≤Nat.dist (2*t.val) (n+1+Fintype.card E))
    (hn:Ln≤Nat.dist (2*(nextClock t).val) (n+1+Fintype.card E)) :
    WindowRowComparison (order:=order) ρ (Fintype.card E) t Lc Ln := by
  have ht := (original_mismatch_probability (order1:=order) ρ hρ hprep hq hp t).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  have hnext := (original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock t)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have hδ:(1/2 : ℝ)^Lc<1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hLc)
  have h := typical_and_rare_bounds (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t))
    (tropicalIndex (n+1) (Fintype.card E) t) (tropicalIndex (n+1) (Fintype.card E) (nextClock t))
    _ _ ht hnext hδ
  have hw := weighted_TV_identity (scheduleLaw (order:=order))
    (originalReadout (order:=order) ρ t) (originalReadout (order:=order) ρ (nextClock t)) (tropicalIndex (n+1) (Fintype.card E) (nextClock t))
  exact ⟨hw.le.trans hnext,h.2.2.2,h.1,h.2.1,h.2.2.1⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem original_classical_window_rows (d : D→Bool) (f : F→Bool) (t : EvaporationClock (n+1))
    (Lc Ln : ℕ) (hLc:0<Lc) (hc:Lc≤Nat.dist (2*t.val) (n+1))
    (hn:Ln≤Nat.dist (2*(nextClock t).val) (n+1)) :
    WindowRowComparison (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0 t Lc Ln := by
  have h := original_source_window_rows (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t Lc Ln hLc
    (by simpa only [Fintype.card_fin,Nat.add_zero] using hc)
    (by simpa only [Fintype.card_fin,Nat.add_zero] using hn)
  simpa only [Fintype.card_fin] using h

theorem original_quantum_window_rows (f : F→Bool) (t : EvaporationClock (n+1))
    (Lc Ln : ℕ) (hLc:0<Lc) (hc:Lc≤Nat.dist (2*t.val) (n+1+Fintype.card D))
    (hn:Ln≤Nat.dist (2*(nextClock t).val) (n+1+Fintype.card D)) :
    WindowRowComparison (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D) t Lc Ln := by
  have hcard:Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_source_window_rows (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) t Lc Ln hLc hc hn

#print axioms original_source_window_rows
#print axioms original_classical_window_rows
#print axioms original_quantum_window_rows
end SixBirdsBH.Prediction.EntropyConditional
