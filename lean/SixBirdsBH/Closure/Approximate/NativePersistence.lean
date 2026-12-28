import SixBirdsBH.Limits.Hiddenness.NativeBinReturn
import SixBirdsBH.Evaporation.ScheduleEmission

/-! Original nearest-up saturation persistence on the actual native source
with zero suffix depth. The initial word may contain arbitrary native gates.
No Clifford spectrum, supplied entropy step, or persistence field is used. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Approximate.NativePersistence
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeSaturationReturn SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.NativeRoundedSaturation SixBirdsBH.Limits.NativeNearestGrid
open SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n L : ℕ}

/-- Actual radiation marginal of a full state, retaining the reference in the
complement. The chart is the original named-wire chart. -/
def cutEntropy (order : W ≃ Fin (n+1))
    (σ : Density (Basis W × Basis E)) (t : ℕ) : ℝ :=
  renyiTwoBits (σ.reindex (LegalSchedule.chart order t)).marginalRight

/-- Moving one physical wire across the original cut changes raw S2 by at
most one bit, for an arbitrary pure full state. -/
theorem cutEntropy_step (order : W ≃ Fin (n+1))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (t : ℕ) (ht : t < n+1) :
    cutEntropy order σ t - 1 ≤ cutEntropy order σ (t+1) ∧
      cutEntropy order σ (t+1) ≤ cutEntropy order σ t + 1 := by
  let e := Equiv.prodCongr (Equiv.refl (Basis (Radiation order t)))
    (splitComplementBasis (E:=E) order t ht)
  let τ := (σ.reindex (LegalSchedule.chart order t)).reindex e
  obtain ⟨v,hv⟩ := (hσ.reindex (LegalSchedule.chart order t)).reindex e
  have hs := pure_one_qubit_emission_step τ (fun a b => v (a,b)) hv
  have hpre : renyiTwoBits τ.marginalRight = cutEntropy order σ t := by
    change renyiTwoBits ((σ.reindex (LegalSchedule.chart order t)).reindex e).marginalRight = _
    rw [density_marginal_reindex_prod]
    rfl
  have hfull : τ.reindex (emissionRegroup _ _ Qubit) =
      (σ.reindex (LegalSchedule.chart order (t+1))).reindex
        (Equiv.prodCongr (radiationSuccessorBasis order t ht) (Equiv.refl _)) := by
    change (((σ.reindex (LegalSchedule.chart order t)).reindex e).reindex _) = _
    rw [density_reindex_trans, density_reindex_trans]
    change σ.reindex ((LegalSchedule.chart order t).trans (e.trans _)) = _
    rw [schedule_emission_diagram]
    rfl
  have hpost : renyiTwoBits (τ.reindex (emissionRegroup _ _ Qubit)).marginalRight =
      cutEntropy order σ (t+1) := by
    rw [hfull, density_marginal_reindex_prod, renyiTwoBits_reindex]
    rfl
  rwa [hpre,hpost] at hs

/-- All positive clocks use the very same sampled initial native matrix;
zero suffix depth is a concrete source choice, not a readout assumption. -/
theorem empty_suffix_prefix (order : W ≃ Fin (n+1))
    (x : NativeHistory order L (fun _ => 0)) (t : ℕ) (ht : 0 < t) :
    (nativeSampledSchedule order x).prefixMatrix t = nativeWordMatrix x.1 := by
  rw [native_sampled_positive_prefix order x t ht]
  have he : nativeTailPrefix order x.2 t = [] := by
    unfold nativeTailPrefix
    apply List.flatMap_eq_nil_iff.mpr
    intro c hc
    simp
  rw [he]
  simp [nativeListMatrix, Decoding.placedWordMatrix]

/-- Full physical/reference state return at every positive original clock. -/
theorem nativeEntropy_cut_return (order : W ≃ Fin (n+1))
    (x : NativeHistory order L (fun _ => 0))
    (σ : Density (Basis W × Basis E)) (t : ℕ) (ht : 0 < t) :
    nativeEntropy order x σ.marginalRight t =
      cutEntropy order (physicalEvolution σ (nativeWordMatrix x.1)
        (native_word_isometry x.1)) t := by
  unfold cutEntropy
  rw [show LegalSchedule.chart (E:=E) order t =
    purificationCut (cutBasisEquiv (physicalCut order t)) from rfl,
    purificationCut_marginal, physicalEvolution_marginal]
  unfold nativeEntropy nativePrefixRenyiTwo nativePrefixDensity
  simp only [empty_suffix_prefix order x t ht]

/-- Raw entropy step for the original native source, including clock zero. -/
theorem nativeEntropy_step (order : W ≃ Fin (n+1))
    (x : NativeHistory order L (fun _ => 0))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (t : ℕ) (ht : t < n+1) :
    nativeEntropy order x σ.marginalRight t - 1 ≤
      nativeEntropy order x σ.marginalRight (t+1) := by
  by_cases hz : t=0
  · subst t
    rw [nativeEntropy_zero]
    have h := renyiTwoBits_nonneg
      (((nativePrefixDensity order x 1 σ.marginalRight).reindex
        (cutBasisEquiv (physicalCut order 1))).marginalRight)
    have h0 : 0 ≤ nativeEntropy order x σ.marginalRight (0+1) := h
    linarith
  · rw [nativeEntropy_cut_return order x σ t (Nat.pos_of_ne_zero hz),
      nativeEntropy_cut_return order x σ (t+1) (by omega)]
    exact (cutEntropy_step order _ (physicalEvolution_pure σ hσ _ _) t ht).1

theorem nearestGrid_mono (j : ℕ) {a b : ℝ} (h : a ≤ b) :
    nearestGrid j a ≤ nearestGrid j b := by
  unfold nearestGrid
  exact div_le_div_of_nonneg_right (by exact_mod_cast nearestGridIndex_mono j h)
    (Nat.cast_nonneg j)

/-- Integer translations commute with the literal upward-tie quantizer.
Consequently the one-bit step incurs zero additional rounding loss. -/
theorem nearestGrid_step (j : ℕ) (hj : 0 < j) {a b : ℝ}
    (hb : 0 ≤ b) (h : a-1 ≤ b) :
    nearestGrid j a - 1 ≤ nearestGrid j b := by
  have hm := nearestGrid_mono j (show a ≤ b+1 by linarith)
  rw [nearestGrid_add_one j hj b hb] at hm
  linarith

theorem roundedEntropy_step (j : ℕ) (hj : 0 < j) (order : W ≃ Fin (n+1))
    (x : NativeHistory order L (fun _ => 0))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (t : ℕ) (ht : t < n+1) :
    roundedEntropy j order x σ.marginalRight t - 1 ≤
      roundedEntropy j order x σ.marginalRight (t+1) :=
  nearestGrid_step j hj (renyiTwoBits_nonneg _)
    (nativeEntropy_step order x σ hσ t ht)

/-- Actual inaccessible-reference ceiling survives exact integer-endpoint
rounding; the original Hawking clamp therefore remains visible. -/
theorem roundedEntropy_le_complement (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (x : NativeHistory order L depth)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (t : ℕ) (ht : t ≤ n+1) :
    roundedEntropy j order x σ.marginalRight t ≤
      (n+1 : ℝ)-t+Fintype.card E := by
  have hc := nativeEntropy_le_tropical order x σ hσ ⟨t,by omega⟩
  have hb : nativeEntropy order x σ.marginalRight t ≤
      ((n+1-t+Fintype.card E : ℕ) : ℝ) :=
    hc.trans (by exact_mod_cast min_le_right t (n+1-t+Fintype.card E))
  have hm := nearestGrid_mono j hb
  rw [nearestGrid_nat j _ hj] at hm
  simpa only [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one] using hm

/-- Persistence begins at the SAME original rounded first-hit clock. -/
theorem roundedTime_persistent (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) (x : NativeHistory order L (fun _ => 0))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (t : ℕ) (hst : roundedTime j hj order x σ hp ≤ t) (ht : t ≤ n+1) :
    Saturated (n+1) (Fintype.card E) (roundedEntropy j order x σ.marginalRight) t :=
  saturated_persistent (roundedTime_spec j hj order x σ hp).2
    (roundedEntropy_step j hj order x σ hσ) hst ht

/-- Strict mismatch with the actual clamped Hawking successor at every
post-saturation emission, on that same original native trajectory. -/
theorem roundedTime_hawking_wrong (j : ℕ) (hj : 0 < j)
    (order : W ≃ Fin (n+1)) (x : NativeHistory order L (fun _ => 0))
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (t : ℕ) (hst : roundedTime j hj order x σ hp ≤ t) (ht : t < n+1) :
    roundedEntropy j order x σ.marginalRight (t+1) <
      min (roundedEntropy j order x σ.marginalRight t + 1) (n+1 : ℝ) :=
  by
    simpa only [Nat.cast_add, Nat.cast_one] using
      hawking_clamped_wrong ht
        (roundedTime_persistent j hj order x σ hσ hp t hst (by omega))
        (roundedEntropy_le_radiation j hj order x σ.marginalRight t (by omega))
        (by simpa using roundedEntropy_le_complement j hj order x σ hσ (t+1) (by omega))

#print axioms cutEntropy_step
#print axioms empty_suffix_prefix
#print axioms nativeEntropy_cut_return
#print axioms nativeEntropy_step
#print axioms roundedEntropy_step
#print axioms roundedEntropy_le_complement
#print axioms roundedTime_persistent
#print axioms roundedTime_hawking_wrong
end SixBirdsBH.Closure.Approximate.NativePersistence
