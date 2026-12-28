import SixBirdsBH.Prediction.EntropyGrid
import SixBirdsBH.Limits.Saturation.Estimates
import SixBirdsBH.Limits.EarlyClassical.Incidence

/-! UNCHECKED. Original conditioned Clifford entropy readouts are ACTUAL
integers, and a mismatch from the earned ceiling incurs one bit and X≥1. -/
noncomputable section
namespace SixBirdsBH.Prediction.EntropyConditional
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.Saturation
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical

/-- Clock-only tropical target in the actual finite entropy grid. -/
def tropicalIndex (N q : ℕ) (t : EvaporationClock N) : EntropyGrid N :=
  ⟨min t.val (N-t.val+q),by have := t.isLt;omega⟩

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {N : ℕ} {order : P≃Fin N}

def sourceIndex (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : EvaporationClock N) : EntropyGrid N := entropyIndex N (S.entropy ρ t.val)

theorem prepared_source_index_exact (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm)) (t : EvaporationClock N) :
    ((sourceIndex S ρ t).val : ℝ)=S.entropy ρ t.val := by
  obtain ⟨s,hs,he⟩ := schedule_entropy_integral_of_prepared S ρ hprep t.val
  simp only [sourceIndex,he,entropyIndex_nat N s (hs.trans (Nat.min_le_right _ _))]

theorem index_mismatch_iff (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm)) (t : EvaporationClock N) (q : ℕ) :
    sourceIndex S ρ t≠tropicalIndex N q t ↔ S.entropy ρ t.val≠(min t.val (N-t.val+q) : ℕ) := by
  apply not_congr
  constructor
  · intro h
    have hh := congrArg (fun i : EntropyGrid N=>(i.val : ℝ)) h
    dsimp only at hh
    rw [prepared_source_index_exact S ρ hprep t] at hh
    exact hh
  · intro h
    apply Fin.ext
    have hh := (prepared_source_index_exact S ρ hprep t).trans h
    exact_mod_cast hh

variable {n : ℕ} {order1 : P≃Fin (n+1)}

theorem integral_mismatch_excess (S : LegalSchedule order1) (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (t : EvaporationClock (n+1))
    (hm:sourceIndex S ρ t≠tropicalIndex (n+1) (Fintype.card E) t) :
    1≤originalExcess S ρ t := by
  obtain ⟨s,hs,he⟩ := schedule_entropy_integral_of_prepared S ρ hprep t.val
  have hceil := original_pure_entropy_ceiling S ρ hρ t
  rw [he] at hceil
  have hle : s ≤ min t.val (n+1-t.val+Fintype.card E) := by exact_mod_cast hceil
  have hn := (index_mismatch_iff S ρ hprep t (Fintype.card E)).mp hm
  rw [he] at hn
  have hne : s ≠ min t.val (n+1-t.val+Fintype.card E) := by exact_mod_cast hn
  have hgap : (1 : ℝ)≤(min t.val (n+1-t.val+Fintype.card E) : ℕ)-S.entropy ρ t.val := by
    rw [he]
    have hnat : s+1≤ min t.val (n+1-t.val+Fintype.card E) := by omega
    have hr : (s : ℝ)+1≤(min t.val (n+1-t.val+Fintype.card E) : ℕ) := by exact_mod_cast hnat
    linarith
  have h := entropy_gap_excess S ρ t (min t.val (n+1-t.val+Fintype.card E)) 1 hgap
  simpa only [one_mul,Real.exp_log (by norm_num : (0 : ℝ)<2),show (2 : ℝ)-1=1 by norm_num] using h

theorem original_mismatch_probability (ρ : Density (Basis P × Basis E))
    (hρ:HasPureKet ρ) (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=order1)) (fun x=>
      sourceIndex (sampledSchedule x.1 x.2) ρ t≠tropicalIndex (n+1) (Fintype.card E) t)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card E) := by
  apply le_trans (event_mass_le_mean (scheduleLaw (order:=order1))
    (fun x=>originalExcess (sampledSchedule x.1 x.2) ρ t) _
    (fun x=>original_excess_nonneg _ ρ hρ t)
    (fun x hm=>integral_mismatch_excess _ ρ hρ hprep t hm))
    (original_mean_excess_bound (order:=order1) ρ hq hp t)

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem classical_initial_prepared (d : D→Bool) (f : F→Bool) :
    HasCliffordPreparation ((classicalScheduleInitial (Z:=Z) d f).reindex
      (sumBasisEquiv (ClassicalWires D F Z) (Fin 0)).symm) :=
  (classicalConditioned_prepared d f).tensor (basis_hasCliffordPreparation _)

theorem quantum_initial_prepared (f : F→Bool) :
    HasCliffordPreparation ((quantumScheduleInitial (D:=D) (Z:=Z) f).reindex
      (sumBasisEquiv (ClassicalWires D F Z) D).symm) := by
  unfold quantumScheduleInitial
  rw [quantum_source_wire]
  exact (quantumConditioned_prepared f).relabel quantumPhysicalSplit

theorem original_classical_mismatch_probability (d : D→Bool) (f : F→Bool)
    (t : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      sourceIndex (sampledSchedule x.1 x.2) (classicalScheduleInitial (Z:=Z) d f) t≠
        tropicalIndex (n+1) 0 t)≤(1/2 : ℝ)^Nat.dist (2*t.val) (n+1) := by
  have h := original_mismatch_probability (order1:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t
  simpa only [Fintype.card_fin,Nat.add_zero] using h

theorem original_quantum_mismatch_probability (f : F→Bool) (t : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>
      sourceIndex (sampledSchedule x.1 x.2) (quantumScheduleInitial (D:=D) (Z:=Z) f) t≠
        tropicalIndex (n+1) (Fintype.card D) t)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card D) := by
  have hcard : Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_mismatch_probability (order1:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f) t

#print axioms prepared_source_index_exact
#print axioms index_mismatch_iff
#print axioms integral_mismatch_excess
#print axioms original_mismatch_probability
#print axioms classical_initial_prepared
#print axioms quantum_initial_prepared
#print axioms original_classical_mismatch_probability
#print axioms original_quantum_mismatch_probability
end SixBirdsBH.Prediction.EntropyConditional
