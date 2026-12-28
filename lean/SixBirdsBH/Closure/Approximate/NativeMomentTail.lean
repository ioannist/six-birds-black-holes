import SixBirdsBH.Limits.Hiddenness.NativeBinTails

/-! Raw actual purity means imply quarter-bit deficit tails under an arbitrary
finite law on retained native histories. No iid source moment is imported. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Closure.Approximate.NativeMomentTail
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeSaturationReturn SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open SixBirdsBH.Limits.Hiddenness.NativeTwoMomentTails
open SixBirdsBH.Limits.Hiddenness.NativeBinTails
open SixBirdsBH.Limits.PurityProfileBound SixBirdsBH.Limits.UniformPurity

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n len : ℕ} {depth : Fin n → ℕ}

/-- The floor is paid by actual radiation dimension and full purification. -/
theorem original_purity_floor (order : W ≃ Fin (n+1))
    (x : NativeHistory order len depth) (σ : Density (Basis W × Basis E))
    (hσ : HasPureKet σ) (c : EvaporationClock (n+1)) :
    1/(2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val ≤
      nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight := by
  rw [← physical_baseline_tropical (E:=E) order c]
  exact native_purity_baseline (physicalCut order c.val) order x c.val σ hσ

/-- Non-strict deficit implies a non-strict purity tail, retaining equality. -/
theorem quarter_deficit_purity (order : W ≃ Fin (n+1))
    (x : NativeHistory order len depth) (σ : Density (Basis W × Basis E))
    (c : EvaporationClock (n+1))
    (hbad : (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ) -
      nativeEntropy order x σ.marginalRight c.val ≥ 1/4) :
    purityThreshold 2 (tropicalCeiling (n+1) (Fintype.card E) c.val) ≤
      nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight := by
  let M := tropicalCeiling (n+1) (Fintype.card E) c.val
  let p := nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight
  have hp : 0 < p := purity_pos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htlog : Real.log (purityThreshold 2 M) = (-(M : ℝ)+1/4)*Real.log 2 := by
    rw [purityThreshold_rpow]
    simp only [Real.rpow_eq_pow]
    rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)]
    norm_num [binMargin]
  apply (Real.log_le_log_iff (purityThreshold_pos 2 M) hp).mp
  rw [htlog]
  have he : nativeEntropy order x σ.marginalRight c.val = -Real.log p/Real.log 2 :=
    nativePrefixRenyiTwo_log (physicalCut order c.val) order x c.val σ.marginalRight
  have hS : -Real.log p/Real.log 2 ≤ (M : ℝ)-1/4 := by
    rw [he] at hbad
    change (M : ℝ)-(-Real.log p/Real.log 2) ≥ 1/4 at hbad
    linarith
  have hl := (div_le_iff₀ hlog2).mp hS
  nlinarith

/-- binDelta 2 is literally 2^(1/4)-1. -/
theorem quarter_deficit_excess (order : W ≃ Fin (n+1))
    (x : NativeHistory order len depth) (σ : Density (Basis W × Basis E))
    (c : EvaporationClock (n+1))
    (hbad : (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ) -
      nativeEntropy order x σ.marginalRight c.val ≥ 1/4) :
    binDelta 2 ≤ (2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val *
      nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight - 1 := by
  have hp := quarter_deficit_purity order x σ c hbad
  rw [purityThreshold] at hp
  have hd : 0 < (2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val := by positivity
  have hm := (div_le_iff₀ hd).mp hp
  nlinarith

/-- Arbitrary actual finite-law raw purity mean to the original bad event.
nu may be nonuniform. P0+e2 is only a RAW mean bound, not an entropy claim. -/
theorem arbitrary_law_quarter_tail (order : W ≃ Fin (n+1))
    (nu : FiniteLaw (NativeHistory order len depth))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (c : EvaporationClock (n+1)) (P0 e2 : ℝ)
    (hmean : (∑ x, nu.mass x *
      nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight) ≤ P0+e2) :
    eventMass nu (fun x =>
      (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ) -
        nativeEntropy order x σ.marginalRight c.val ≥ 1/4) ≤
      ((2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val * (P0+e2)-1)/binDelta 2 := by
  let D : ℝ := (2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val
  let X (x : NativeHistory order len depth) : ℝ :=
    D*nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight-1
  have hD : 0 < D := by dsimp [D]; positivity
  have hX (x : NativeHistory order len depth) : 0 ≤ X x := by
    have hf := original_purity_floor order x σ hσ c
    change 1/D ≤ _ at hf
    have hm := (div_le_iff₀ hD).mp hf
    dsimp [X]
    nlinarith
  have hEX : (∑ x,nu.mass x*X x) =
      D*(∑ x,nu.mass x*
        nativePrefixPurity (physicalCut order c.val) order x c.val σ.marginalRight)-1 := by
    simp only [X,mul_sub,mul_one,Finset.sum_sub_distrib,nu.total]
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℝ => z-1)
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hEXle : (∑ x,nu.mass x*X x) ≤ D*(P0+e2)-1 := by
    rw [hEX]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmean hD.le) 1
  have hmarkov := finite_union_markov (T:=Unit) nu (fun x _ => X x)
    (fun _ => D*(P0+e2)-1) (fun x _ => hX x) (fun _ => hEXle)
    (binDelta 2) (binDelta_pos 2 (by decide))
  have htail : eventMass nu (fun x => binDelta 2 ≤ X x) ≤
      (D*(P0+e2)-1)/binDelta 2 := by
    simpa only [exists_const,Fintype.sum_unique] using hmarkov
  apply (finite_event_mass_mono nu _ _ ?_).trans htail
  intro x hx
  exact quarter_deficit_excess order x σ c hx

/-- Exact actual mean form, without any source-law restriction. -/
theorem arbitrary_law_quarter_tail_exact (order : W ≃ Fin (n+1))
    (nu : FiniteLaw (NativeHistory order len depth))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (c : EvaporationClock (n+1)) :
    eventMass nu (fun x =>
      (tropicalCeiling (n+1) (Fintype.card E) c.val : ℝ) -
        nativeEntropy order x σ.marginalRight c.val ≥ 1/4) ≤
      ((2 : ℝ)^tropicalCeiling (n+1) (Fintype.card E) c.val *
        (∑ x,nu.mass x*nativePrefixPurity (physicalCut order c.val)
          order x c.val σ.marginalRight)-1)/binDelta 2 := by
  simpa only [add_zero] using arbitrary_law_quarter_tail order nu σ hσ c
    (∑ x,nu.mass x*nativePrefixPurity (physicalCut order c.val)
      order x c.val σ.marginalRight) 0 (by simp)

#print axioms original_purity_floor
#print axioms quarter_deficit_purity
#print axioms quarter_deficit_excess
#print axioms arbitrary_law_quarter_tail
#print axioms arbitrary_law_quarter_tail_exact
end SixBirdsBH.Closure.Approximate.NativeMomentTail
