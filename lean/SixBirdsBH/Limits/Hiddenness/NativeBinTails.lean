import SixBirdsBH.Limits.Hiddenness.NativeBinReturn
import SixBirdsBH.Limits.Hiddenness.NativeTwoMomentTails
import SixBirdsBH.Limits.Hiddenness.FiniteMagnitude

/-!
Actual original-grid bin error under the retained native source, using the
earned two-moment law. The catalogue is averaged as a law, not unioned as a
support. This is a quantitative magnitude input, not strict catalogue closure.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.Hiddenness.NativeBinTails

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeWordSource NativeMomentRepresentation NativeMomentNorms
open NativeSaturationReturn NativeRoundedSaturation NativeRows NativeBinReturn
open NativeTwoMomentTails FiniteMagnitude PurityProfileBound UniformPurity

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

theorem physical_baseline_tropical (order : W ≃ Fin (n+1))
    (c : EvaporationClock (n+1)) :
    cutBaseline (physicalCut order c.val) (Fintype.card (Basis E)) =
      1 / (2 : ℝ) ^ tropicalCeiling (n+1) (Fintype.card E) c.val := by
  have hc : c.val ≤ n+1 := by have := c.isLt; omega
  have ha : (Fintype.card (Basis (Radiation order c.val)) : ℝ) = (2 : ℝ)^c.val := by
    simp [Basis, Qubit, radiation_card order c.val hc]
  have hb : (Fintype.card (Basis (Hole order c.val)) : ℝ) = (2 : ℝ)^(n+1-c.val) := by
    simp [Basis, Qubit, hole_card order c.val]
  have hr : (Fintype.card (Basis E) : ℝ) = (2 : ℝ)^Fintype.card E := by
    simp [Basis, Qubit]
  rw [cutBaseline, ha, hb, hr, ← pow_add]
  by_cases h : c.val ≤ n+1-c.val+Fintype.card E
  · rw [tropicalCeiling, min_eq_left h, max_eq_left]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  · have h' : n+1-c.val+Fintype.card E ≤ c.val := le_of_not_ge h
    rw [tropicalCeiling, min_eq_right h', max_eq_right]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h')

/-- Finite, source-derived bill at the actual original clock and grid. -/
def binTailBill (j : ℕ) (order : W ≃ Fin (n+1)) (L : ℕ)
    (ell : ℕ) (c : EvaporationClock (n+1)) : ℝ :=
  (min (1 / (Fintype.card (Basis (Radiation order c.val)) : ℝ))
      (1 / ((Fintype.card (Basis (Hole order c.val)) : ℝ) * (2 : ℝ)^ell)) +
    ((Fintype.card (Basis W) : ℝ) / (2 : ℝ)^ell) * nativeRate (W := W)^L) /
    (binDelta j * cutBaseline (physicalCut order c.val) ((2 : ℝ)^ell))

theorem native_original_bin_tail (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      roundedIndex j hj order h σ.marginalRight c ≠
        tropicalBin (n+1) (Fintype.card E) j c) ≤
      binTailBill j order L (Fintype.card E) c := by
  have htail := native_two_sided_purity_tail (physicalCut order c.val)
    order L depth c.val hc σ hσ hp (binDelta j) (binDelta_pos j hj)
  have hsub : eventMass (nativeHistoryLaw order L depth) (fun h =>
      roundedIndex j hj order h σ.marginalRight c ≠
        tropicalBin (n+1) (Fintype.card E) j c) ≤
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        (1+binDelta j) * cutBaseline (physicalCut order c.val) (Fintype.card (Basis E)) <
          nativePrefixPurity (physicalCut order c.val) order h c.val σ.marginalRight) := by
    apply finite_event_mass_mono
    intro h hne
    have ht := native_index_mismatch_purity j hj order h σ hσ c hne
    simpa only [physical_baseline_tropical, purityThreshold, div_eq_mul_inv, one_mul] using ht
  have hdim : (Fintype.card (Basis E) : ℝ) = (2 : ℝ)^Fintype.card E := by
    simp [Basis, Qubit]
  simpa only [binTailBill, hdim] using hsub.trans htail

section ActualCatalogue

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)]

theorem classical_original_bin_tail (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (l : ClassicalCatalog D F) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) ≤
      binTailBill j order L 0 c := by
  simpa only [classicalIndex, Fintype.card_fin] using
    native_original_bin_tail j hj order L depth (classicalScheduleInitial (Z := Z) l.1 l.2)
      (classicalScheduleInitial_pure l.1 l.2)
      (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) l.1 l.2) c hc

theorem quantum_original_bin_tail (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (f : F → Bool) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) ≤
      binTailBill j order L (Fintype.card D) c :=
  native_original_bin_tail j hj order L depth (quantumScheduleInitial (D := D) (Z := Z) f)
    (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f) c hc

/-- Actual full original classical catalogue bad MASS, without a 2^(m+k)
loss. It follows from independent source bounds for every conditioned input. -/
theorem mean_classical_catalogue_bin_error (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    (∑ h : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass h *
      readoutError (classicalPrior (D := D) (F := F))
        (classicalIndex j hj order h c) (tropicalBin (n+1) 0 j c)) ≤
      binTailBill j order L 0 c :=
  mean_readoutError_le _ _ _ _ _ (fun l => classical_original_bin_tail j hj order L depth c hc l)

theorem mean_quantum_catalogue_bin_error (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) :
    (∑ h : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass h *
      readoutError (quantumPrior (F := F))
        (quantumIndex j hj order h c) (tropicalBin (n+1) (Fintype.card D) j c)) ≤
      binTailBill j order L (Fintype.card D) c :=
  mean_readoutError_le _ _ _ _ _ (fun f => quantum_original_bin_tail j hj order L depth c hc f)

end ActualCatalogue

#print axioms physical_baseline_tropical
#print axioms native_original_bin_tail
#print axioms classical_original_bin_tail
#print axioms quantum_original_bin_tail
#print axioms mean_classical_catalogue_bin_error
#print axioms mean_quantum_catalogue_bin_error

end SixBirdsBH.Limits.Hiddenness.NativeBinTails
