import SixBirdsBH.Closure.Approximate.SelectedNativeHistory
import SixBirdsBH.Replica.Scrambling.SelectedCutPurity

/-! Purity means for the same selected and padded word at every clock, with
the radiation cut and preparation from the original native observation law. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedNativePurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedNativeHistory

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩

local instance : MeasurableSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := borel _

variable (order : Physical Z ≃ Fin (n+1)) (q : Physical Z) {η : ℝ}
variable (net : SelectedNet (Physical Z) η)

/-- Every positive clock uses the selected word's full operator followed by
the actual radiation cut. The diagram preserves the full density. -/
theorem selected_native_prefix_purity (t : ℕ) (ht : 0 < t)
    (ρ : Density (Basis (Physical Z))) (U : Matrix.unitaryGroup (Basis (Physical Z)) ℂ) :
    nativePrefixPurity (physicalCut order t) order (selectedHistory order q net U) t ρ =
      encodedCutPurity (physicalCut order t) ρ (nativeGramWordUnitary net.length net.word (net.select U)) := by
  have hm := padded_history_matrix order q net.length net.word (net.select U) t ht
  unfold nativePrefixPurity nativePrefixDensity encodedCutPurity selectedHistory
  have he : ρ.encode
        ((nativeSampledSchedule order (paddedHistory order q net.length net.word (net.select U))).prefixMatrix t)
        ((nativeSampledSchedule order (paddedHistory order q net.length net.word (net.select U))).prefix_isometry t) =
      ρ.encode (nativeWordMatrix (net.word (net.select U)))
        (native_word_isometry (net.word (net.select U))) := by
    apply SixBirdsBH.Evaporation.density_ext
    simp only [Density.encode, hm]
  rw [he]
  rfl

/-- Raw conditional purity on the physical carrier, retaining the rank
parameter of the original reference-bearing preparation. -/
theorem selected_native_positive_mean (t : ℕ) (ht : 0 < t) (hN : t ≤ n+1)
    (ρ : Density (Basis (Physical Z))) (r : ℝ) (hr : 1 ≤ r) (hρ : purity ρ = 1/r) :
    (∑ x, (selectedLaw order q net).mass x *
      nativePrefixPurity (physicalCut order t) order x t ρ) ≤
      1/(2 : ℝ)^t + 1/((2 : ℝ)^(n+1-t)*r) + 4*η := by
  rw [selected_law_average order q net
    (fun x => nativePrefixPurity (physicalCut order t) order x t ρ)]
  simp_rw [selected_native_prefix_purity order q net t ht ρ]
  have hm := selected_cut_purity_mean_bound (physicalCut order t) ρ r
    (lt_of_lt_of_le zero_lt_one hr) hρ
    (nativeGramWordUnitary net.length net.word ∘ net.select)
    ((measurable_of_countable _).comp net.measurable_select) net.close
  have hrad : Fintype.card (Basis (Radiation order t)) = 2^t := by
    simp [Basis, Qubit, radiation_card order t hN]
  have hhole : Fintype.card (Basis (Hole order t)) = 2^(n+1-t) := by
    simp [Basis, Qubit, hole_card order t]
  rw [hrad, hhole, Nat.cast_pow, Nat.cast_pow] at hm
  apply hm.trans
  have ha : (1 : ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have hb : (1 : ℝ) ≤ 2^(n+1-t) := one_le_pow₀ (by norm_num)
  have hab : (1 : ℝ) < 2^t * 2^(n+1-t) := by
    rw [← pow_add, Nat.add_sub_of_le hN]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have h := (invariantPurity_excess_bounds _ _ r ha hb hr hab).2
  linarith

theorem selected_native_zero_mean (ρ : Density (Basis (Physical Z))) :
    (∑ x, (selectedLaw order q net).mass x *
      nativePrefixPurity (physicalCut order 0) order x 0 ρ) ≤ 1 := by
  rw [← (selectedLaw order q net).total]
  exact Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right
    ((selectedLaw order q net).nonneg x) (purity_le_one _))

#print axioms selected_native_prefix_purity
#print axioms selected_native_positive_mean
#print axioms selected_native_zero_mean

end SixBirdsBH.Closure.Approximate.SelectedNativePurity
