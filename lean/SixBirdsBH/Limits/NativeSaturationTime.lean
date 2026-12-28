import SixBirdsBH.Limits.NativeSaturationReturn
import SixBirdsBH.Limits.Saturation.Estimates
import SixBirdsBH.Prediction.OriginalSaturation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt

/-!
Source candidate only; no compiler receipt is asserted.

Actual native first-saturation clocks on the same retained history, using the
existing genuine bounded minimum. The sufficient native depth is constructed
from the actual earned operator norm. No persistence law, desired probability,
or geometric-decay criterion is a final source hypothesis.

This file returns a finite clock window and its failure probability. It uses
the unrounded original entropy. NativeSaturationReturn separately retains the
explicit raw margin for fixed-grid rounding; no quantizer is identified here.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeSaturationTime

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Prediction.OriginalSaturation
open NativeWordSource NativeMomentRepresentation NativeMomentNorms NativeSaturationReturn
open PurityProfileBound UniformPurity

section ActualDepth

variable (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]

/-- A sufficient geometric depth exists because the ACTUAL native operator
norm has already been proved to lie in [0,1). -/
theorem exists_native_mixing_depth :
    ∃ L : ℕ, nativeRate (W := W) ^ L ≤ (2 : ℝ) ^ (-5 * (Fintype.card W : ℤ)) := by
  have hq := native_moment_contraction (W := W)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one
    (zpow_pos (by norm_num : (0 : ℝ) < 2) (-5 * (Fintype.card W : ℤ))) hq.2.1
  exact ⟨L, hL.le⟩

/-- Declared actual sufficient native depth. This is a construction from q,
not a supplied q^L estimate or an assumed mixing-time field. -/
def nativeMixingDepth : ℕ := Nat.find (exists_native_mixing_depth W)

theorem nativeMixingDepth_spec :
    nativeRate (W := W) ^ nativeMixingDepth W ≤
      (2 : ℝ) ^ (-5 * (Fintype.card W : ℤ)) :=
  Nat.find_spec (exists_native_mixing_depth W)

/-- Any larger native depth, such as a maximum with another declared source
depth, retains the same moment bill. -/
theorem nativeMixingDepth_larger (L : ℕ) (hL : nativeMixingDepth W ≤ L) :
    nativeRate (W := W) ^ L ≤ (2 : ℝ) ^ (-5 * (Fintype.card W : ℤ)) := by
  have hq := native_moment_contraction (W := W)
  exact (pow_le_pow_of_le_one hq.1 hq.2.1.le hL).trans (nativeMixingDepth_spec W)

end ActualDepth

section ActualPath

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

def nativeEntropy (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (ρ : Density (Basis W)) (t : ℕ) : ℝ :=
  nativePrefixRenyiTwo (physicalCut order t) order x t ρ

/-- The early bound is earned from the actual radiation Hilbert dimension. -/
theorem nativeEntropy_le_radiation (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : ℕ) (ht : t ≤ n+1) :
    nativeEntropy order x ρ t ≤ (t : ℝ) := by
  have h := renyiTwoBits_le_qubits
    (((nativePrefixDensity order x t ρ).reindex (cutBasisEquiv (physicalCut order t))).marginalRight)
  rw [radiation_card order t ht] at h
  exact h

/-- Clock zero is explicitly retained and has zero actual radiation entropy. -/
theorem nativeEntropy_zero (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) : nativeEntropy order x ρ 0 = 0 := by
  apply le_antisymm
  · simpa using nativeEntropy_le_radiation order x ρ 0 (by omega)
  · exact renyiTwoBits_nonneg _

/-- The accepted terminal chart identity is geometric and applies to EVERY
physical density, without a Clifford-distribution restriction. -/
theorem terminal_physical_radiation_return (order : W ≃ Fin (n+1))
    (ρ : Density (Basis W)) :
    ((((ρ.reindex (cutBasisEquiv (physicalCut order (n+1)))).marginalRight).reindex
      (wireBasisEquiv (terminalRadiation order)))) = ρ := by
  let σ : Density (Basis W × Basis (Fin 0)) :=
    ρ.tensor (basisState (zeroWord (Fin 0)))
  have h := terminal_radiation_density (E := Fin 0) order σ
  change (((σ.reindex (NativePurityLower.purificationCut
    (cutBasisEquiv (physicalCut order (n+1))))).marginalRight).reindex
      (wireBasisEquiv (terminalRadiation order))) = σ.marginalRight at h
  rw [NativePurityLower.purificationCut_marginal] at h
  simpa only [σ, density_tensor_marginal] using h

/-- At terminal emission the observed entropy is the initial physical
entropy, proved by actual density return and unitary invariance. -/
theorem nativeEntropy_terminal (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) : nativeEntropy order x ρ (n+1) = renyiTwoBits ρ := by
  let τ := nativePrefixDensity order x (n+1) ρ
  have hterminal := terminal_physical_radiation_return order τ
  have hreindex := renyiTwoBits_reindex
    ((τ.reindex (cutBasisEquiv (physicalCut order (n+1)))).marginalRight)
      (wireBasisEquiv (terminalRadiation order))
  rw [hterminal] at hreindex
  calc
    _ = renyiTwoBits τ := hreindex.symm
    _ = renyiTwoBits ρ := renyiTwoBits_encode ρ _ _

theorem physical_entropy_of_reference_purity (ρ : Density (Basis W))
    (hp : purity ρ = 1 / (Fintype.card (Basis E) : ℝ)) :
    renyiTwoBits ρ = (Fintype.card E : ℝ) := by
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity ρ) / Real.log 2 = _
  rw [hp]
  have hd : (Fintype.card (Basis E) : ℝ) = (2 : ℝ) ^ Fintype.card E := by
    simp [Basis, Qubit]
  rw [hd]
  simp only [one_div, Real.log_inv, Real.log_pow, neg_neg]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- Terminal existence comes from the actual conditioned physical purity;
there is no supplied saturation-existence field. -/
theorem native_saturation_exists (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    ∃ t, t ≤ n+1 ∧ Saturated (n+1) (Fintype.card E)
      (nativeEntropy order x σ.marginalRight) t := by
  apply quantum_saturation_exists
  rw [nativeEntropy_terminal]
  exact physical_entropy_of_reference_purity σ.marginalRight hp

/-- ONE genuine first-Saturated clock on the actual native entropy path. -/
def nativeTime (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) : ℕ :=
  saturationTime (n+1) (Fintype.card E) (nativeEntropy order x σ.marginalRight)
    (native_saturation_exists order x σ hp)

theorem nativeTime_spec (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    nativeTime order x σ hp ≤ n+1 ∧ Saturated (n+1) (Fintype.card E)
      (nativeEntropy order x σ.marginalRight) (nativeTime order x σ hp) :=
  saturationTime_spec _ _ _ _

theorem nativeTime_minimal (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (t : ℕ) (ht : t < nativeTime order x σ hp) :
    ¬Saturated (n+1) (Fintype.card E) (nativeEntropy order x σ.marginalRight) t :=
  saturationTime_minimal _ _ _ _ t ht

/-- Natural division equals ceil((N+ell-1)/2), including its parity cases. -/
theorem nativeTime_lower (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    (n+1+Fintype.card E)/2 ≤ nativeTime order x σ hp := by
  have hs := nativeTime_spec order x σ hp
  exact Saturation.saturated_radiation_lower hs.2
    (nativeEntropy_le_radiation order x σ.marginalRight _ hs.1)

/-- Clock-zero saturation is isolated explicitly, rather than being discarded
by a positive-prefix tail. In positive widths it occurs only at N+ell<=1. -/
theorem nativeTime_zero_iff (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    nativeTime order x σ hp = 0 ↔ n+1+Fintype.card E ≤ 1 := by
  constructor
  · intro hz
    have hs := (nativeTime_spec order x σ hp).2
    rw [hz] at hs
    unfold Saturated at hs
    rw [nativeEntropy_zero] at hs
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero] at hs
    have hreal : ((n+1+Fintype.card E : ℕ) : ℝ) ≤ 1 := by
      push_cast
      linarith
    exact_mod_cast hreal
  · intro hsmall
    apply Nat.eq_zero_of_le_zero
    apply saturationTime_le _ _ _ _ 0 (by omega)
    unfold Saturated
    rw [nativeEntropy_zero]
    have hreal : ((n+1+Fintype.card E : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsmall
    push_cast at hreal ⊢
    linarith

end ActualPath

section FiniteWindow

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

/-- Failure at the first hitting clock is contained in failure at ONE later
cut. This implication needs no saturation-persistence law. -/
theorem nativeTime_tail (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth W ≤ L) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order L depth) (fun x => t < nativeTime order x σ hp) ≤
      (2 : ℝ) ^ (((n+1 : ℕ) : ℤ) + (Fintype.card E : ℤ) - 2 * (t : ℤ)) +
        (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  have hW : Fintype.card W = n+1 := by simpa using Fintype.card_congr order
  have hq := nativeMixingDepth_larger W L hL
  rw [hW] at hq
  have htail := native_qubit_onebit_entropy_tail order L depth t ht0 ht σ hσ hp hq
  have hthreshold : ((n+1-t+Fintype.card E : ℕ) : ℝ) - 1 =
      (n+1 : ℝ) - t + Fintype.card E - 1 := by
    rw [Nat.cast_add, Nat.cast_sub ht]
    push_cast
    ring
  rw [hthreshold] at htail
  apply (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ ?_).trans htail
  intro x hx
  have hmin := nativeTime_minimal order x σ hp t hx
  unfold Saturated nativeEntropy at hmin
  exact lt_of_not_ge (by simpa only [Nat.cast_add,Nat.cast_one] using hmin)

def windowUpper (N ell w : ℕ) : ℕ := (N+ell+1)/2 + w

theorem window_exponent (N ell w : ℕ) :
    (2 : ℝ) ^ ((N : ℤ) + (ell : ℤ) - 2 * (windowUpper N ell w : ℤ)) ≤
      (4 : ℝ) ^ (-(w : ℤ)) := by
  have hcenter : N+ell ≤ 2*((N+ell+1)/2) := by omega
  calc
    _ ≤ (2 : ℝ) ^ (-2 * (w : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by unfold windowUpper; omega)
    _ = ((2 : ℝ) ^ (2 : ℤ)) ^ (-(w : ℤ)) := by
      rw [← zpow_mul]
      congr 1
      ring
    _ = (4 : ℝ) ^ (-(w : ℤ)) := by norm_num

/-- Complete finite clock window on the actual source. The selected depth is
earned from q; no q^L criterion is a theorem hypothesis. The theorem also
covers windows extending beyond the terminal clock, where failure is empty. -/
theorem nativeTime_window (order : W ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order (nativeMixingDepth W) depth) (fun x =>
      nativeTime order x σ hp < (n+1+Fintype.card E)/2 ∨
        windowUpper (n+1) (Fintype.card E) w < nativeTime order x σ hp) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  classical
  let t := windowUpper (n+1) (Fintype.card E) w
  have hevent : (fun x : NativeHistory order (nativeMixingDepth W) depth =>
      nativeTime order x σ hp < (n+1+Fintype.card E)/2 ∨ t < nativeTime order x σ hp) =
      (fun x => t < nativeTime order x σ hp) := by
    funext x
    apply propext
    simp only [not_lt.mpr (nativeTime_lower order x σ hp), false_or]
  change eventMass _ (fun x => nativeTime order x σ hp < _ ∨ t < nativeTime order x σ hp) ≤ _
  rw [hevent]
  by_cases ht : t ≤ n+1
  · have ht0 : 0 < t := by dsimp [t, windowUpper]; omega
    apply (nativeTime_tail order (nativeMixingDepth W) depth le_rfl t ht0 ht σ hσ hp).trans
    dsimp only [t]
    have he := window_exponent (n+1) (Fintype.card E) w
    linarith
  · have hnone : ∀ x : NativeHistory order (nativeMixingDepth W) depth,
        ¬t < nativeTime order x σ hp := by
      intro x
      have hx := (nativeTime_spec order x σ hp).1
      omega
    simp only [eventMass, hnone, if_false, Finset.sum_const_zero]
    positivity

/-- A declared sublinear clock window, with its actual finite failure bill. -/
theorem nativeTime_sqrt_window (order : W ≃ Fin (n+1)) (depth : Fin n → ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order (nativeMixingDepth W) depth) (fun x =>
      nativeTime order x σ hp < (n+1+Fintype.card E)/2 ∨
        windowUpper (n+1) (Fintype.card E) (Nat.sqrt (n+1)) < nativeTime order x σ hp) ≤
      (4 : ℝ) ^ (-(Nat.sqrt (n+1) : ℤ)) +
        (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) :=
  nativeTime_window order depth (Nat.sqrt (n+1)) σ hσ hp

/-- Deterministic normalization of the earned integer clock window. -/
theorem normalized_window_bound (N ell w k : ℕ) (hN : 0 < N)
    (hlo : (N+ell)/2 ≤ k) (hhi : k ≤ windowUpper N ell w) :
    |(k : ℝ) / (N : ℝ) - 1 / 2| ≤
      ((ell : ℝ) + 3 + 2 * (w : ℝ)) / (2 * (N : ℝ)) := by
  have hlow : N ≤ 2*k+1 := by omega
  have hhigh : 2*k ≤ N+ell+2+2*w := by unfold windowUpper at hhi; omega
  have hlowR : (N : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast hlow
  have hhighR : 2*(k : ℝ) ≤ (N : ℝ)+(ell : ℝ)+2+2*(w : ℝ) := by
    exact_mod_cast hhigh
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < 2 * (N : ℝ) := mul_pos (by norm_num) hNR
  have heq : (k : ℝ)/(N : ℝ)-1/2 = (2*(k : ℝ)-(N : ℝ))/(2*(N : ℝ)) := by
    field_simp [ne_of_gt hNR]
  rw [heq, abs_div, abs_of_pos hden]
  apply (div_le_div_iff_of_pos_right hden).mpr
  apply abs_le.mpr
  constructor <;> nlinarith [(Nat.cast_nonneg ell : (0 : ℝ) ≤ (ell : ℝ)),
    (Nat.cast_nonneg w : (0 : ℝ) ≤ (w : ℝ))]

/-- Finite normalized concentration from actual source clocks. The radius is
explicit, rather than assuming a convergence-in-probability field. -/
theorem nativeTime_normalized_window (order : W ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order (nativeMixingDepth W) depth) (fun x =>
      ((Fintype.card E : ℝ)+3+2*(w : ℝ))/(2*((n+1 : ℕ) : ℝ)) <
        |(nativeTime order x σ hp : ℝ)/((n+1 : ℕ) : ℝ)-1/2|) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  apply (finite_event_mass_mono (nativeHistoryLaw order (nativeMixingDepth W) depth) _ _ ?_).trans
    (nativeTime_window order depth w σ hσ hp)
  intro x hx
  by_contra houtside
  push_neg at houtside
  have hb := normalized_window_bound (n+1) (Fintype.card E) w (nativeTime order x σ hp)
    (by omega) houtside.1 houtside.2
  exact not_lt_of_ge hb hx

end FiniteWindow

section OriginalConditionedTimes

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

/-- Actual classical first time, with source preparation discharged. -/
def nativeClassicalTime (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (d : D → Bool) (f : F → Bool) : ℕ :=
  nativeTime order x (classicalScheduleInitial (Z := Z) d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f)

/-- Actual conditioned quantum first time; Ref is the original diary reference. -/
def nativeQuantumTime (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (f : F → Bool) : ℕ :=
  nativeTime order x (quantumScheduleInitial (D := D) (Z := Z) f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f)

theorem nativeClassicalTime_window (order : ClassicalWires D F Z ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ) (d : D → Bool) (f : F → Bool) :
    eventMass (nativeHistoryLaw order (nativeMixingDepth (ClassicalWires D F Z)) depth) (fun x =>
      nativeClassicalTime order x d f < (n+1)/2 ∨
        windowUpper (n+1) 0 w < nativeClassicalTime order x d f) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  simpa only [nativeClassicalTime, Fintype.card_fin, add_zero] using
    nativeTime_window order depth w (classicalScheduleInitial (Z := Z) d f)
      (classicalScheduleInitial_pure d f)
      (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f)

theorem nativeQuantumTime_window (order : ClassicalWires D F Z ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ) (f : F → Bool) :
    eventMass (nativeHistoryLaw order (nativeMixingDepth (ClassicalWires D F Z)) depth) (fun x =>
      nativeQuantumTime order x f < (n+1+Fintype.card D)/2 ∨
        windowUpper (n+1) (Fintype.card D) w < nativeQuantumTime order x f) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  exact nativeTime_window order depth w (quantumScheduleInitial (D := D) (Z := Z) f)
    (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f)

/-- Original uniform formation law on the same actual source carrier. The
window bill is uniform in catalogue size and all formation scaling regimes. -/
theorem nativeClassicalTime_formation_window (order : ClassicalWires D F Z ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ) (d : D → Bool) :
    eventMass (formationHistoryLaw (F := F) order (nativeMixingDepth (ClassicalWires D F Z)) depth)
      (fun x => nativeClassicalTime order x.2 d x.1 < (n+1)/2 ∨
        windowUpper (n+1) 0 w < nativeClassicalTime order x.2 d x.1) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (nativeClassicalTime_window order depth w d f)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

theorem nativeQuantumTime_formation_window (order : ClassicalWires D F Z ≃ Fin (n+1))
    (depth : Fin n → ℕ) (w : ℕ) :
    eventMass (formationHistoryLaw (F := F) order (nativeMixingDepth (ClassicalWires D F Z)) depth)
      (fun x => nativeQuantumTime order x.2 x.1 < (n+1+Fintype.card D)/2 ∨
        windowUpper (n+1) (Fintype.card D) w < nativeQuantumTime order x.2 x.1) ≤
      (4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (nativeQuantumTime_window order depth w f)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

end OriginalConditionedTimes

#print axioms exists_native_mixing_depth
#print axioms nativeMixingDepth_spec
#print axioms nativeMixingDepth_larger
#print axioms nativeEntropy_le_radiation
#print axioms nativeEntropy_zero
#print axioms terminal_physical_radiation_return
#print axioms nativeEntropy_terminal
#print axioms physical_entropy_of_reference_purity
#print axioms native_saturation_exists
#print axioms nativeTime_spec
#print axioms nativeTime_minimal
#print axioms nativeTime_lower
#print axioms nativeTime_zero_iff
#print axioms nativeTime_tail
#print axioms window_exponent
#print axioms nativeTime_window
#print axioms nativeTime_sqrt_window
#print axioms normalized_window_bound
#print axioms nativeTime_normalized_window
#print axioms nativeClassicalTime_window
#print axioms nativeQuantumTime_window
#print axioms nativeClassicalTime_formation_window
#print axioms nativeQuantumTime_formation_window

end SixBirdsBH.Limits.NativeSaturationTime
