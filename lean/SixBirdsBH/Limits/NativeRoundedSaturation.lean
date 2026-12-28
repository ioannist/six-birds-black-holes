import SixBirdsBH.Limits.NativeNearestGrid
import SixBirdsBH.Limits.NativeSaturationTime

/-!
Source candidate only; no compiler receipt is asserted.

The ORIGINAL nearest-up fixed-grid scalar and its genuine first-Saturated
clock. The scalar is the concrete floor(j*x+1/2)/j quantizer, represented in
the exact finite alphabet. Late first-hit tails come from an actual later
clock and the earned grid-margin Markov bound. No deterministic comparison
of rounded and unrounded first-hit times, persistence law, arbitrary rounding
function, or bin-boundary margin field is used.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeRoundedSaturation

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Prediction.OriginalSaturation
open NativeWordSource NativeMomentRepresentation NativeMomentNorms
open NativeSaturationReturn NativeSaturationTime NativeNearestGrid
open PurityProfileBound UniformPurity

def precisionMargin (j : ℕ) : ℝ := gridMargin (1 / (j : ℝ))
def precisionCost (j : ℕ) : ℝ := (precisionMargin j)⁻¹

theorem grid_width_lt_two (j : ℕ) (hj : 0 < j) : 1 / (j : ℝ) < 2 := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hj
  have hle : 1 / (j : ℝ) ≤ 1 := (div_le_one hjR).mpr hj1
  linarith

theorem precisionMargin_pos (j : ℕ) (hj : 0 < j) : 0 < precisionMargin j :=
  gridMargin_pos (1 / (j : ℝ)) (grid_width_lt_two j hj)

theorem precisionCost_pos (j : ℕ) (hj : 0 < j) : 0 < precisionCost j :=
  inv_pos.mpr (precisionMargin_pos j hj)

section ActualRoundedPath

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

def roundedEntropy (j : ℕ) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : ℕ) : ℝ :=
  nearestGrid j (nativeEntropy order x ρ t)

theorem roundedEntropy_error (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : ℕ) :
    |roundedEntropy j order x ρ t - nativeEntropy order x ρ t| ≤ 1 / (2 * (j : ℝ)) :=
  nearestGrid_error j hj _ (renyiTwoBits_nonneg _)

/-- Integer endpoints and monotonicity preserve the EXACT radiation ceiling;
no extra early-clock loss is necessary for the proposal's quantizer. -/
theorem roundedEntropy_le_radiation (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : ℕ) (ht : t ≤ n+1) :
    roundedEntropy j order x ρ t ≤ (t : ℝ) := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hidx := nearestGridIndex_le t j (nativeEntropy order x ρ t)
    (nativeEntropy_le_radiation order x ρ t ht)
  have hidxR : (nearestGridIndex j (nativeEntropy order x ρ t) : ℝ) ≤
      (t : ℝ) * (j : ℝ) := by exact_mod_cast hidx
  exact (div_le_iff₀ hjR).mpr hidxR

/-- Actual typed lens label in the original finite alphabet at every bounded
physical clock. It is not an opaque real-valued rounding function. -/
def roundedIndex (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : Fin (n+2)) : Fin ((n+1) * j + 1) :=
  finiteGridIndex (n+1) j hj (nativeEntropy order x ρ t.val)
    (renyiTwoBits_nonneg _)
    ((nativeEntropy_le_radiation order x ρ t.val (by have := t.isLt; omega)).trans
      (by exact_mod_cast (show t.val ≤ n+1 by have := t.isLt; omega)))

theorem roundedIndex_value (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) (t : Fin (n+2)) :
    gridValue (roundedIndex j hj order x ρ t) = roundedEntropy j order x ρ t.val := rfl

theorem roundedEntropy_zero (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (ρ : Density (Basis W)) : roundedEntropy j order x ρ 0 = 0 := by
  rw [roundedEntropy, nativeEntropy_zero, nearestGrid_zero j hj]

/-- Terminal entropy is an integer and the actual quantizer fixes it exactly. -/
theorem roundedEntropy_terminal (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    roundedEntropy j order x σ.marginalRight (n+1) = (Fintype.card E : ℝ) := by
  rw [roundedEntropy, nativeEntropy_terminal,
    physical_entropy_of_reference_purity σ.marginalRight hp, nearestGrid_nat j _ hj]

theorem rounded_saturation_exists (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    ∃ t, t ≤ n+1 ∧ Saturated (n+1) (Fintype.card E)
      (roundedEntropy j order x σ.marginalRight) t :=
  quantum_saturation_exists (roundedEntropy_terminal j hj order x σ hp)

/-- Genuine ORIGINAL fixed-grid first hitting time, with existence earned. -/
def roundedTime (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) : ℕ :=
  saturationTime (n+1) (Fintype.card E) (roundedEntropy j order x σ.marginalRight)
    (rounded_saturation_exists j hj order x σ hp)

theorem roundedTime_spec (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    roundedTime j hj order x σ hp ≤ n+1 ∧ Saturated (n+1) (Fintype.card E)
      (roundedEntropy j order x σ.marginalRight) (roundedTime j hj order x σ hp) :=
  saturationTime_spec _ _ _ _

theorem roundedTime_minimal (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (t : ℕ) (ht : t < roundedTime j hj order x σ hp) :
    ¬Saturated (n+1) (Fintype.card E) (roundedEntropy j order x σ.marginalRight) t :=
  saturationTime_minimal _ _ _ _ t ht

theorem roundedTime_lower (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    (n+1+Fintype.card E)/2 ≤ roundedTime j hj order x σ hp := by
  have hs := roundedTime_spec j hj order x σ hp
  exact Saturation.saturated_radiation_lower hs.2
    (roundedEntropy_le_radiation j hj order x σ.marginalRight _ hs.1)

theorem roundedTime_zero_iff (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    roundedTime j hj order x σ hp = 0 ↔ n+1+Fintype.card E ≤ 1 := by
  constructor
  · intro hz
    have hs := (roundedTime_spec j hj order x σ hp).2
    rw [hz] at hs
    unfold Saturated at hs
    rw [roundedEntropy_zero j hj] at hs
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero] at hs
    have hreal : ((n+1+Fintype.card E : ℕ) : ℝ) ≤ 1 := by
      push_cast
      linarith
    exact_mod_cast hreal
  · intro hsmall
    apply Nat.eq_zero_of_le_zero
    apply saturationTime_le _ _ _ _ 0 (by omega)
    unfold Saturated
    rw [roundedEntropy_zero j hj]
    have hreal : ((n+1+Fintype.card E : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsmall
    push_cast at hreal ⊢
    linarith

end ActualRoundedPath

section ActualLateTail

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

theorem hole_reference_log (order : W ≃ Fin (n+1)) (t : ℕ) :
    Real.log ((Fintype.card (Basis (Hole order t)) : ℝ) * (Fintype.card (Basis E) : ℝ)) /
      Real.log 2 = ((n+1-t+Fintype.card E : ℕ) : ℝ) := by
  have hd : (Fintype.card (Basis (Hole order t)) : ℝ) * (Fintype.card (Basis E) : ℝ) =
      (2 : ℝ) ^ (n+1-t+Fintype.card E) := by
    simp [Basis, Qubit, hole_card order t, pow_add]
  rw [hd, Real.log_pow]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- A rounded late failure at ONE ACTUAL CLOCK forces the original raw
grid-margin event. This is not a comparison of first-hit times. -/
theorem rounded_failure_raw_margin (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E))
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (t : ℕ) (ht : t ≤ n+1) (hx : t < roundedTime j hj order x σ hp) :
    nativePrefixRenyiTwo (physicalCut order t) order x t σ.marginalRight <
      Real.log ((Fintype.card (Basis (Hole order t)) : ℝ) *
        (Fintype.card (Basis E) : ℝ)) / Real.log 2 - 1 + (1 / (j : ℝ)) / 2 := by
  have hs : roundedEntropy j order x σ.marginalRight t <
      (n+1 : ℝ) - t + Fintype.card E - 1 := by
    have hmin := roundedTime_minimal j hj order x σ hp t hx
    unfold Saturated at hmin
    exact lt_of_not_ge (by simpa only [Nat.cast_add,Nat.cast_one] using hmin)
  have he := (abs_le.mp (roundedEntropy_error j hj order x σ.marginalRight t)).1
  rw [hole_reference_log, Nat.cast_add, Nat.cast_sub ht]
  change nativeEntropy order x σ.marginalRight t < _
  have hhalf : (1 / (j : ℝ)) / 2 = 1 / (2 * (j : ℝ)) := by rw [div_div, mul_comm]
  rw [hhalf]
  push_cast
  linarith

/-- Actual rounded first-hit tail from the checked ORIGINAL grid-margin
Markov law, retaining its exact multiplicative precision cost. -/
theorem roundedTime_grid_tail (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order L depth) (fun x => t < roundedTime j hj order x σ hp) ≤
      ((Fintype.card (Basis (Hole order t)) : ℝ) * (Fintype.card (Basis E) : ℝ) /
          (Fintype.card (Basis (Radiation order t)) : ℝ) +
        (Fintype.card (Basis (Hole order t)) : ℝ) * (Fintype.card (Basis W) : ℝ) *
          nativeRate (W := W) ^ L) / precisionMargin j := by
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun x hx => rounded_failure_raw_margin j hj order x σ hp t ht hx)).trans
      (native_grid_margin_tail (physicalCut order t) order L depth t ht0 σ hσ hp
        (1 / (j : ℝ)) (grid_width_lt_two j hj))

theorem roundedTime_qubit_tail (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (hL : nativeMixingDepth W ≤ L)
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order L depth) (fun x => t < roundedTime j hj order x σ hp) ≤
      precisionCost j *
        ((2 : ℝ) ^ (((n+1 : ℕ) : ℤ) + (Fintype.card E : ℤ) - 2 * (t : ℤ)) +
          (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
  have hW : Fintype.card W = n+1 := by simpa using Fintype.card_congr order
  have hq := nativeMixingDepth_larger W L hL
  rw [hW] at hq
  have h := roundedTime_grid_tail j hj order L depth t ht0 ht σ hσ hp
  have ha : (Fintype.card (Basis (Radiation order t)) : ℝ) = (2 : ℝ) ^ t := by
    simp [Basis, Qubit, radiation_card order t ht]
  have hb : (Fintype.card (Basis (Hole order t)) : ℝ) = (2 : ℝ) ^ (n+1-t) := by
    simp [Basis, Qubit, hole_card order t]
  have hD : (Fintype.card (Basis W) : ℝ) = (2 : ℝ) ^ (n+1) := by
    simp [Basis, Qubit, hW]
  have hr : (Fintype.card (Basis E) : ℝ) = (2 : ℝ) ^ Fintype.card E := by
    simp [Basis, Qubit]
  have halg := qubit_tail_algebra (n+1) (Fintype.card E) t ht
    (nativeRate (W := W) ^ L) (precisionMargin j) (precisionMargin_pos j hj) hq
  rw [← ha, ← hb, ← hD, ← hr] at halg
  apply h.trans (halg.trans_eq ?_)
  exact div_eq_inv_mul _ _

/-- Complete finite ORIGINAL rounded first-hit window. The native initial
depth is constructed from q<1, with the same original retained suffix law. -/
theorem roundedTime_window (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (hL : nativeMixingDepth W ≤ L) (w : ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      roundedTime j hj order x σ hp < (n+1+Fintype.card E)/2 ∨
        windowUpper (n+1) (Fintype.card E) w < roundedTime j hj order x σ hp) ≤
      precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
  classical
  let t := windowUpper (n+1) (Fintype.card E) w
  have hevent : (fun x : NativeHistory order L depth =>
      roundedTime j hj order x σ hp < (n+1+Fintype.card E)/2 ∨
        t < roundedTime j hj order x σ hp) = (fun x => t < roundedTime j hj order x σ hp) := by
    funext x
    apply propext
    simp only [not_lt.mpr (roundedTime_lower j hj order x σ hp), false_or]
  change eventMass _ (fun x => roundedTime j hj order x σ hp < _ ∨ t < roundedTime j hj order x σ hp) ≤ _
  rw [hevent]
  by_cases ht : t ≤ n+1
  · have ht0 : 0 < t := by dsimp [t, windowUpper]; omega
    apply (roundedTime_qubit_tail j hj order L depth hL t ht0 ht σ hσ hp).trans
    apply mul_le_mul_of_nonneg_left _ (precisionCost_pos j hj).le
    dsimp only [t]
    have he := window_exponent (n+1) (Fintype.card E) w
    linarith
  · have hnone : ∀ x : NativeHistory order L depth,
        ¬t < roundedTime j hj order x σ hp := by
      intro x
      have hx := (roundedTime_spec j hj order x σ hp).1
      omega
    simp only [eventMass, hnone, if_false, Finset.sum_const_zero]
    have hc := precisionCost_pos j hj
    positivity

end ActualLateTail

section ActualOriginalFormation

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

def roundedClassicalTime (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (d : D → Bool) (f : F → Bool) : ℕ :=
  roundedTime j hj order x (classicalScheduleInitial (Z := Z) d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f)

def roundedQuantumTime (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (f : F → Bool) : ℕ :=
  roundedTime j hj order x (quantumScheduleInitial (D := D) (Z := Z) f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f)

theorem roundedClassicalTime_window (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth (ClassicalWires D F Z) ≤ L)
    (w : ℕ) (d : D → Bool) (f : F → Bool) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      roundedClassicalTime j hj order x d f < (n+1)/2 ∨
        windowUpper (n+1) 0 w < roundedClassicalTime j hj order x d f) ≤
      precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
  simpa only [roundedClassicalTime, Fintype.card_fin, add_zero] using
    roundedTime_window j hj order L depth hL w (classicalScheduleInitial (Z := Z) d f)
      (classicalScheduleInitial_pure d f)
      (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f)

theorem roundedQuantumTime_window (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth (ClassicalWires D F Z) ≤ L)
    (w : ℕ) (f : F → Bool) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      roundedQuantumTime j hj order x f < (n+1+Fintype.card D)/2 ∨
        windowUpper (n+1) (Fintype.card D) w < roundedQuantumTime j hj order x f) ≤
      precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) :=
  roundedTime_window j hj order L depth hL w (quantumScheduleInitial (D := D) (Z := Z) f)
    (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f)

/-- Original formation prior, evaluated per actual conditioned member. -/
theorem roundedClassicalTime_formation_window (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth (ClassicalWires D F Z) ≤ L)
    (w : ℕ) (d : D → Bool) :
    eventMass (formationHistoryLaw (F := F) order L depth)
      (fun x => roundedClassicalTime j hj order x.2 d x.1 < (n+1)/2 ∨
        windowUpper (n+1) 0 w < roundedClassicalTime j hj order x.2 d x.1) ≤
      precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        (precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)))) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (roundedClassicalTime_window j hj order L depth hL w d f)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

theorem roundedQuantumTime_formation_window (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (hL : nativeMixingDepth (ClassicalWires D F Z) ≤ L) (w : ℕ) :
    eventMass (formationHistoryLaw (F := F) order L depth)
      (fun x => roundedQuantumTime j hj order x.2 x.1 < (n+1+Fintype.card D)/2 ∨
        windowUpper (n+1) (Fintype.card D) w < roundedQuantumTime j hj order x.2 x.1) ≤
      precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        (precisionCost j * ((4 : ℝ) ^ (-(w : ℤ)) + (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)))) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left (roundedQuantumTime_window j hj order L depth hL w f)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

end ActualOriginalFormation

#print axioms grid_width_lt_two
#print axioms precisionMargin_pos
#print axioms precisionCost_pos
#print axioms roundedEntropy_error
#print axioms roundedEntropy_le_radiation
#print axioms roundedIndex_value
#print axioms roundedEntropy_zero
#print axioms roundedEntropy_terminal
#print axioms rounded_saturation_exists
#print axioms roundedTime_spec
#print axioms roundedTime_minimal
#print axioms roundedTime_lower
#print axioms roundedTime_zero_iff
#print axioms hole_reference_log
#print axioms rounded_failure_raw_margin
#print axioms roundedTime_grid_tail
#print axioms roundedTime_qubit_tail
#print axioms roundedTime_window
#print axioms roundedClassicalTime_window
#print axioms roundedQuantumTime_window
#print axioms roundedClassicalTime_formation_window
#print axioms roundedQuantumTime_formation_window

end SixBirdsBH.Limits.NativeRoundedSaturation
