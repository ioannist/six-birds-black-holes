import SixBirdsBH.Limits.Hiddenness.NativeRows
import SixBirdsBH.Limits.NativePurityLower

/-!
SOURCE CONSTRUCTION ONLY: no compiler receipt is asserted here.

Exact deterministic return from the actual marginal purity to the original
nearest-up entropy bin, on one retained native history. The tropical ceiling
is earned from radiation dimension and the full physical purification with
its inaccessible reference. Conditioned classical and quantum catalogue
members then instantiate the actual NativeRows lens. No source probability,
concentration estimate, entropy-ceiling field, or desired row is assumed.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ENNReal

namespace SixBirdsBH.Limits.Hiddenness.NativeBinReturn
attribute [local instance] Classical.propDecidable

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeWordSource NativeMomentNorms NativeSaturationReturn NativeSaturationTime
open NativeRoundedSaturation NativeNearestGrid
open NativeRows

/-- Integer Page ceiling, with the actual reference qubit count. -/
def tropicalCeiling (N ell t : ℕ) : ℕ := min t (N-t+ell)

/-- The specified original grid label M*j, including the clock-zero boundary. -/
def tropicalBin (N ell j : ℕ) (c : EvaporationClock N) : Fin (N*j+1) :=
  ⟨tropicalCeiling N ell c.val*j, by
    have hc : c.val ≤ N := by have := c.isLt; omega
    have hM : tropicalCeiling N ell c.val ≤ N :=
      (min_le_left _ _).trans hc
    exact lt_of_le_of_lt (Nat.mul_le_mul_right j hM) (Nat.lt_succ_self _)⟩

def binMargin (j : ℕ) : ℝ := 1 / (2*(j : ℝ))

def binDelta (j : ℕ) : ℝ := Real.rpow 2 (binMargin j)-1

/-- Tail-friendly form of 2^(-M+1/(2j)). -/
def purityThreshold (j M : ℕ) : ℝ := (1+binDelta j)/(2 : ℝ)^M

theorem binMargin_pos (j : ℕ) (hj : 0 < j) : 0 < binMargin j := by
  unfold binMargin
  positivity

theorem binMargin_mul (j : ℕ) (hj : 0 < j) : (j : ℝ)*binMargin j=1/2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  unfold binMargin
  field_simp [hj0]
  <;> ring

theorem binDelta_pos (j : ℕ) (hj : 0 < j) : 0 < binDelta j := by
  exact sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ)<2) (binMargin_pos j hj))

theorem one_add_binDelta (j : ℕ) : 1+binDelta j=Real.rpow 2 (binMargin j) := by
  unfold binDelta
  ring

theorem purityThreshold_pos (j M : ℕ) : 0 < purityThreshold j M := by
  rw [purityThreshold,one_add_binDelta]
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)

theorem purityThreshold_rpow (j M : ℕ) :
    purityThreshold j M=Real.rpow 2 (-(M : ℝ)+binMargin j) := by
  rw [purityThreshold,one_add_binDelta]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_add (by norm_num : (0 : ℝ)<2),
    Real.rpow_neg (by norm_num : (0 : ℝ)≤2),Real.rpow_natCast]
  ring

private theorem threshold_log (j M : ℕ) :
    Real.log (purityThreshold j M)=(-(M : ℝ)+binMargin j)*Real.log 2 := by
  rw [purityThreshold_rpow]
  simp only [Real.rpow_eq_pow]
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)]

/-- Exact entropy/purity cutoff, including equality at the upward midpoint. -/
theorem entropy_cutoff_iff_purity {I : Type*} [Fintype I] [DecidableEq I]
    (j M : ℕ) (ρ : Density I) :
    (M : ℝ)-binMargin j ≤ renyiTwoBits ρ ↔ purity ρ ≤ purityThreshold j M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [renyiTwoBits_eq_purity]
  change (M : ℝ)-binMargin j ≤ -Real.log (purity ρ)/Real.log 2 ↔ _
  rw [le_div_iff₀ hlog2,
    ← Real.log_le_log_iff (purity_pos ρ) (purityThreshold_pos j M),threshold_log]
  constructor <;> intro h <;> nlinarith

private theorem nearest_at_ceiling_iff (j : ℕ) (hj : 0 < j)
    (x : ℝ) (hx : 0 ≤ x) (M : ℕ) (hM : x ≤ (M : ℝ)) :
    nearestGridIndex j x=M*j ↔ (M : ℝ)-binMargin j ≤ x := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hm := binMargin_mul j hj
  have hupper := mul_le_mul_of_nonneg_left hM hjR.le
  rw [nearestGridIndex_eq_iff j x hx]
  push_cast
  constructor
  · rintro ⟨hlo,_⟩
    apply (mul_le_mul_iff_right₀ hjR).mp
    nlinarith
  · intro hlo
    have hl := mul_le_mul_of_nonneg_left hlo hjR.le
    constructor <;> nlinarith

section ActualPureSource

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

/-- Both sides of the tropical ceiling are derived for the ACTUAL physical
prefix. The reference remains in the complement of the radiation cut. -/
theorem nativeEntropy_le_tropical (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (c : EvaporationClock (n+1)) :
    nativeEntropy order h σ.marginalRight c.val ≤
      (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ) := by
  have hc : c.val ≤ n+1 := by have := c.isLt; omega
  have hrad := nativeEntropy_le_radiation order h σ.marginalRight c.val hc
  have hlow := nativeExcess_nonneg (physicalCut order c.val) order h c.val σ hσ
  have hd : (Fintype.card (Basis (Hole order c.val)) : ℝ) *
      (Fintype.card (Basis E) : ℝ) = (2 : ℝ)^(n+1-c.val+Fintype.card E) := by
    simp [Basis,Qubit,hole_card,pow_add]
  have hp : 1/(2 : ℝ)^(n+1-c.val+Fintype.card E) ≤
      nativePrefixPurity (physicalCut order c.val) order h c.val σ.marginalRight := by
    have h := sub_nonneg.mp hlow
    simpa only [nativeExcess,hd] using h
  have hl := Real.log_le_log
    (by positivity : (0 : ℝ)<1/(2 : ℝ)^(n+1-c.val+Fintype.card E)) hp
  simp only [one_div,Real.log_inv,Real.log_pow] at hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcomp : nativeEntropy order h σ.marginalRight c.val ≤
      (n+1-c.val+Fintype.card E : ℕ) := by
    rw [nativeEntropy,nativePrefixRenyiTwo_log]
    exact (div_le_iff₀ hlog2).mpr (by linarith)
  simpa only [tropicalCeiling,Nat.cast_min] using le_min hrad hcomp

/-- The actual nearest-up label is the specified tropical integer label
exactly when the actual entropy is above its lower midpoint. -/
theorem native_index_eq_entropy_iff (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hσ : HasPureKet σ) (c : EvaporationClock (n+1)) :
    roundedIndex j hj order h σ.marginalRight c =
        tropicalBin (n+1) (Fintype.card E) j c ↔
      (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ)-binMargin j ≤
        nativeEntropy order h σ.marginalRight c.val := by
  rw [Fin.ext_iff]
  exact nearest_at_ceiling_iff j hj _ (renyiTwoBits_nonneg _) _
    (nativeEntropy_le_tropical order h σ hσ c)

theorem native_index_eq_purity_iff (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hσ : HasPureKet σ) (c : EvaporationClock (n+1)) :
    roundedIndex j hj order h σ.marginalRight c =
        tropicalBin (n+1) (Fintype.card E) j c ↔
      nativePrefixPurity (physicalCut order c.val) order h c.val σ.marginalRight ≤
        purityThreshold j (tropicalCeiling (n+1) (Fintype.card E) c.val) := by
  rw [native_index_eq_entropy_iff j hj order h σ hσ c]
  exact entropy_cutoff_iff_purity j _ _

/-- A mismatch is strictly above the threshold, because equality rounds UP. -/
theorem native_index_mismatch_purity (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hσ : HasPureKet σ) (c : EvaporationClock (n+1))
    (hne : roundedIndex j hj order h σ.marginalRight c ≠
      tropicalBin (n+1) (Fintype.card E) j c) :
    purityThreshold j (tropicalCeiling (n+1) (Fintype.card E) c.val) <
      nativePrefixPurity (physicalCut order c.val) order h c.val σ.marginalRight :=
  lt_of_not_ge (fun hp => hne ((native_index_eq_purity_iff j hj order h σ hσ c).mpr hp))

theorem native_index_mismatch_excess (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (σ : Density (Basis W × Basis E))
    (hσ : HasPureKet σ) (c : EvaporationClock (n+1))
    (hne : roundedIndex j hj order h σ.marginalRight c ≠
      tropicalBin (n+1) (Fintype.card E) j c) :
    binDelta j/(2 : ℝ)^(tropicalCeiling (n+1) (Fintype.card E) c.val) <
      nativePrefixPurity (physicalCut order c.val) order h c.val σ.marginalRight -
        1/(2 : ℝ)^(tropicalCeiling (n+1) (Fintype.card E) c.val) := by
  have hp := native_index_mismatch_purity j hj order h σ hσ c hne
  rw [purityThreshold,add_div] at hp
  linarith

end ActualPureSource

section ConditionedOriginal

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

def classicalPurity (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F) : ℝ :=
  nativePrefixPurity (physicalCut order c.val) order h c.val
    (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight

def quantumPurity (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (h : NativeHistory order L depth)
    (c : EvaporationClock (n+1)) (f : F → Bool) : ℝ :=
  nativePrefixPurity (physicalCut order c.val) order h c.val
    (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight

theorem classical_bin_purity_iff (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F) :
    classicalIndex j hj order h c l=tropicalBin (n+1) 0 j c ↔
      classicalPurity order h c l ≤ purityThreshold j (tropicalCeiling (n+1) 0 c.val) := by
  simpa only [classicalIndex,classicalPurity,Fintype.card_fin] using
    native_index_eq_purity_iff j hj order h (classicalScheduleInitial (Z:=Z) l.1 l.2)
      (classicalScheduleInitial_pure l.1 l.2) c

theorem quantum_bin_purity_iff (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (f : F → Bool) :
    quantumIndex j hj order h c f=tropicalBin (n+1) (Fintype.card D) j c ↔
      quantumPurity order h c f ≤
        purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val) :=
  native_index_eq_purity_iff j hj order h (quantumScheduleInitial (D:=D) (Z:=Z) f)
    (quantumScheduleInitial_pure f) c

theorem classical_mismatch_purity (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F)
    (hne : classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) :
    purityThreshold j (tropicalCeiling (n+1) 0 c.val)<classicalPurity order h c l :=
  lt_of_not_ge (fun hp => hne ((classical_bin_purity_iff j hj order h c l).mpr hp))

theorem quantum_mismatch_purity (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) (f : F → Bool)
    (hne : quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) :
    purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val)<quantumPurity order h c f :=
  lt_of_not_ge (fun hp => hne ((quantum_bin_purity_iff j hj order h c f).mpr hp))

/-- An all-catalogue purity condition at two actual clocks earns the original
Dirac conditional row and zero CD. This is a deterministic sufficient return,
not an asserted high-probability all-catalogue concentration theorem. -/
theorem classical_purity_same_bins_return (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1))
    (hc : ∀ l, classicalPurity order h c l ≤ purityThreshold j (tropicalCeiling (n+1) 0 c.val))
    (hn : ∀ l, classicalPurity order h (nextClock c) l ≤
      purityThreshold j (tropicalCeiling (n+1) 0 (nextClock c).val)) :
    classicalRow j hj order h c (c,tropicalBin (n+1) 0 j c) =
      FiniteLaw.point (nextClock c,tropicalBin (n+1) 0 j (nextClock c)) ∧
    classicalCD j hj order h c=0 := by
  have hs := classical_same_bins_return j hj order h c
    (tropicalBin (n+1) 0 j c) (tropicalBin (n+1) 0 j (nextClock c))
    (fun l => (classical_bin_purity_iff j hj order h c l).mpr (hc l))
    (fun l => (classical_bin_purity_iff j hj order h (nextClock c) l).mpr (hn l))
  exact ⟨hs.2.2.1,hs.2.2.2⟩

theorem quantum_purity_same_bins_return (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1))
    (hc : ∀ f, quantumPurity order h c f ≤
      purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val))
    (hn : ∀ f, quantumPurity order h (nextClock c) f ≤
      purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) (nextClock c).val)) :
    quantumRow j hj order h c (c,tropicalBin (n+1) (Fintype.card D) j c) =
      FiniteLaw.point (nextClock c,tropicalBin (n+1) (Fintype.card D) j (nextClock c)) ∧
    quantumCD j hj order h c=0 := by
  have hs := quantum_same_bins_return j hj order h c
    (tropicalBin (n+1) (Fintype.card D) j c)
    (tropicalBin (n+1) (Fintype.card D) j (nextClock c))
    (fun f => (quantum_bin_purity_iff j hj order h c f).mpr (hc f))
    (fun f => (quantum_bin_purity_iff j hj order h (nextClock c) f).mpr (hn f))
  exact ⟨hs.2.2.1,hs.2.2.2⟩

end ConditionedOriginal

#print axioms tropicalCeiling
#print axioms tropicalBin
#print axioms binMargin
#print axioms binDelta
#print axioms purityThreshold
#print axioms binMargin_pos
#print axioms binMargin_mul
#print axioms binDelta_pos
#print axioms one_add_binDelta
#print axioms purityThreshold_pos
#print axioms purityThreshold_rpow
#print axioms entropy_cutoff_iff_purity
#print axioms nativeEntropy_le_tropical
#print axioms native_index_eq_entropy_iff
#print axioms native_index_eq_purity_iff
#print axioms native_index_mismatch_purity
#print axioms native_index_mismatch_excess
#print axioms classicalPurity
#print axioms quantumPurity
#print axioms classical_bin_purity_iff
#print axioms quantum_bin_purity_iff
#print axioms classical_mismatch_purity
#print axioms quantum_mismatch_purity
#print axioms classical_purity_same_bins_return
#print axioms quantum_purity_same_bins_return

end SixBirdsBH.Limits.Hiddenness.NativeBinReturn
