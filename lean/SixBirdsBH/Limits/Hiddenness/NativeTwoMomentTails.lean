import SixBirdsBH.Limits.NativeSaturationReturn

/-!
Two-sided finite purity concentration on the original retained native source.
The baseline is the larger of the actual radiation dimension bound and the
actual purification-complement dimension bound. This controls catalogue bad
MASS; it does not claim all catalogue members are good simultaneously.
-/

noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Limits.Hiddenness.NativeTwoMomentTails

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open NativeWordSource NativeMomentRepresentation NativeMomentNorms
open NativeSaturationReturn PurityProfileBound UniformPurity

variable {W R H E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E] {n : ℕ}

/-- The actual purity floor, including both sides of the Page crossing. -/
def cutBaseline (cut : W ≃ R ⊕ H) (r : ℝ) : ℝ :=
  max (1 / (Fintype.card (Basis R) : ℝ))
    (1 / ((Fintype.card (Basis H) : ℝ) * r))

theorem cutBaseline_pos (cut : W ≃ R ⊕ H) (r : ℝ) : 0 < cutBaseline cut r := by
  have ha : 0 < (Fintype.card (Basis R) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Basis R)
  exact (one_div_pos.mpr ha).trans_le (le_max_left _ _)

/-- Both pointwise floors are physical matrix facts, not assumed rank data. -/
theorem native_purity_baseline (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ) :
    cutBaseline cut (Fintype.card (Basis E)) ≤
      nativePrefixPurity cut order x t σ.marginalRight := by
  apply max_le
  · simpa only [one_div, nativePrefixPurity] using
      inv_card_le_purity
        (((nativePrefixDensity order x t σ.marginalRight).reindex (cutBasisEquiv cut)).marginalRight)
  · exact NativePurityLower.physical_unitary_purity_lower (cutBasisEquiv cut) σ hσ
      ((nativeSampledSchedule order x).prefixMatrix t)
      ((nativeSampledSchedule order x).prefix_isometry t)

/-- Actual mean excess above the LARGER physical floor. The smaller floor
is the finite concentration scale on either side of the crossing. -/
theorem native_mean_baseline_excess (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (ρ : Density (Basis W)) (r : ℝ) (hr : 1 ≤ r) (hp : purity ρ = 1 / r) :
    (∑ x : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass x *
      (nativePrefixPurity cut order x t ρ - cutBaseline cut r)) ≤
      min (1 / (Fintype.card (Basis R) : ℝ))
        (1 / ((Fintype.card (Basis H) : ℝ) * r)) +
      ((Fintype.card (Basis W) : ℝ) / r) * nativeRate (W := W) ^ L := by
  have hm := nativeExcess_mean_le cut order L depth t ht ρ r hr hp
  have he : (∑ x : NativeHistory order L depth,
      (nativeHistoryLaw order L depth).mass x * nativeExcess cut order x t ρ r) =
      (∑ x : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass x *
        nativePrefixPurity cut order x t ρ) -
        1 / ((Fintype.card (Basis H) : ℝ) * r) := by
    simp only [nativeExcess, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, (nativeHistoryLaw order L depth).total, one_mul]
  rw [he] at hm
  have he' : (∑ x : NativeHistory order L depth,
      (nativeHistoryLaw order L depth).mass x *
        (nativePrefixPurity cut order x t ρ - cutBaseline cut r)) =
      (∑ x : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass x *
        nativePrefixPurity cut order x t ρ) - cutBaseline cut r := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (nativeHistoryLaw order L depth).total, one_mul]
  rw [he', cutBaseline]
  have hsplit := min_add_max
    (1 / (Fintype.card (Basis R) : ℝ))
    (1 / ((Fintype.card (Basis H) : ℝ) * r))
  linarith

/-- Source-derived two-sided relative purity tail under ONE retained native
history. No catalogue-size factor or per-cut circuit redraw is introduced. -/
theorem native_two_sided_purity_tail (cut : W ≃ R ⊕ H)
    (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) * cutBaseline cut (Fintype.card (Basis E)) <
        nativePrefixPurity cut order x t σ.marginalRight) ≤
      (min (1 / (Fintype.card (Basis R) : ℝ))
          (1 / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ))) +
        ((Fintype.card (Basis W) : ℝ) / (Fintype.card (Basis E) : ℝ)) *
          nativeRate (W := W) ^ L) /
        (δ * cutBaseline cut (Fintype.card (Basis E))) := by
  let r : ℝ := Fintype.card (Basis E)
  let base := cutBaseline cut r
  let X (x : NativeHistory order L depth) : ℝ :=
    nativePrefixPurity cut order x t σ.marginalRight - base
  have hr : 1 ≤ r := by
    change 1 ≤ (Fintype.card (Basis E) : ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis E))
  have hb : 0 < base := cutBaseline_pos cut r
  have hmarkov := finite_union_markov (T := Unit) (nativeHistoryLaw order L depth)
    (fun x _ => X x)
    (fun _ => min (1 / (Fintype.card (Basis R) : ℝ))
      (1 / ((Fintype.card (Basis H) : ℝ) * r)) +
      ((Fintype.card (Basis W) : ℝ) / r) * nativeRate (W := W) ^ L)
    (fun x _ => sub_nonneg.mpr (native_purity_baseline cut order x t σ hσ))
    (fun _ => native_mean_baseline_excess cut order L depth t ht σ.marginalRight r hr hp)
    (δ * base) (mul_pos hδ hb)
  have hmarkov' : eventMass (nativeHistoryLaw order L depth)
      (fun x => δ * base ≤ X x) ≤
      (min (1 / (Fintype.card (Basis R) : ℝ))
        (1 / ((Fintype.card (Basis H) : ℝ) * r)) +
        ((Fintype.card (Basis W) : ℝ) / r) * nativeRate (W := W) ^ L) / (δ * base) := by
    simpa only [exists_const, Fintype.sum_unique] using hmarkov
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun x hx => by change δ * base ≤ nativePrefixPurity cut order x t σ.marginalRight - base; nlinarith)).trans hmarkov'

section ActualConditioned

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)]

/-- Every original classical diary/formation member satisfies the same actual
source estimate. Its purity and purification hypotheses are discharged. -/
theorem native_classical_two_sided_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (d : D → Bool) (f : F → Bool) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) * cutBaseline cut 1 < nativePrefixPurity cut order x t
        (classicalScheduleInitial (Z := Z) d f).marginalRight) ≤
      (min (1 / (Fintype.card (Basis R) : ℝ)) (1 / (Fintype.card (Basis H) : ℝ)) +
        (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
          nativeRate (W := ClassicalWires D F Z) ^ L) / (δ * cutBaseline cut 1) := by
  have h := native_two_sided_purity_tail cut order L depth t ht
    (classicalScheduleInitial (Z := Z) d f) (classicalScheduleInitial_pure d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f) δ hδ
  simpa only [Basis, Fintype.card_fun, Fintype.card_fin, pow_zero,
    Nat.cast_one, mul_one, div_one] using h

/-- The conditioned quantum catalogue retains the actual diary reference
dimension 2^m; formation is not mixed before the entropy is evaluated. -/
theorem native_quantum_two_sided_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (f : F → Bool) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) * cutBaseline cut (Fintype.card (Basis D)) < nativePrefixPurity cut order x t
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight) ≤
      (min (1 / (Fintype.card (Basis R) : ℝ))
          (1 / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ))) +
        ((Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) / (Fintype.card (Basis D) : ℝ)) *
          nativeRate (W := ClassicalWires D F Z) ^ L) /
        (δ * cutBaseline cut (Fintype.card (Basis D))) := by
  exact native_two_sided_purity_tail cut order L depth t ht
    (quantumScheduleInitial (D := D) (Z := Z) f) (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f) δ hδ

end ActualConditioned

#print axioms cutBaseline_pos
#print axioms native_purity_baseline
#print axioms native_mean_baseline_excess
#print axioms native_two_sided_purity_tail
#print axioms native_classical_two_sided_tail
#print axioms native_quantum_two_sided_tail

end SixBirdsBH.Limits.Hiddenness.NativeTwoMomentTails
