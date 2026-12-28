import SixBirdsBH.Limits.NativeMomentNorms
import SixBirdsBH.Limits.NativePurityLower
import SixBirdsBH.Limits.UniformPurity.Profile

/-!
Source candidate only; no compiler receipt is asserted.

Actual finite native-history purity tails, including the original independent
formation prior. Nonnegative excesses and their means are derived from the
owned source, purification and moment endpoints. The explicit positive margin
delta retains the factor needed when a fixed-grid entropy readout changes the
raw one-bit tolerance. No independent redraw of the circuit at each cut occurs.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.NativeSaturationReturn

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open NativeWordSource NativeMomentRepresentation NativeMomentNorms NativeMomentPurity
open PurityProfileBound UniformPurity

section ActualExcess

variable {W R H E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E] {n : ℕ}

def nativeExcess (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) (r : ℝ) : ℝ :=
  nativePrefixPurity cut order x t ρ - 1 / ((Fintype.card (Basis H) : ℝ) * r)

/-- Pointwise positivity is paid by the actual full purification, before any
expectation or source randomization. -/
theorem nativeExcess_nonneg (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ) :
    0 ≤ nativeExcess cut order x t σ.marginalRight (Fintype.card (Basis E)) := by
  simpa only [nativeExcess, nativePrefixPurity, nativePrefixDensity] using
    NativePurityLower.physical_unitary_excess_nonneg (cutBasisEquiv cut) σ hσ
      ((nativeSampledSchedule order x).prefixMatrix t)
      ((nativeSampledSchedule order x).prefix_isometry t)

/-- Actual finite expected excess. The physical input purity is the preparation
parameter; no moment or expected-excess bound is an endpoint premise. -/
theorem nativeExcess_mean_le (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (ρ : Density (Basis W)) (r : ℝ) (hr : 1 ≤ r) (hρ : purity ρ = 1 / r) :
    (∑ x : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass x *
      nativeExcess cut order x t ρ r) ≤
      1 / (Fintype.card (Basis R) : ℝ) +
        ((Fintype.card (Basis W) : ℝ) / r) * nativeRate (W := W) ^ L := by
  have herr := native_history_purity_error cut order L depth t ht ρ r
    (lt_of_lt_of_le zero_lt_one hr) hρ
  have hupper := (abs_le.mp herr).2
  have ha : 1 ≤ (Fintype.card (Basis R) : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis R))
  have hb : 1 ≤ (Fintype.card (Basis H) : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis H))
  have hD : 1 < (Fintype.card (Basis W) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Basis W)
  rw [cut_dimension_mul cut] at hD
  have hbase := (invariantPurity_excess_bounds _ _ _ ha hb hr hD).2
  have hmean : (∑ x : NativeHistory order L depth,
      (nativeHistoryLaw order L depth).mass x * nativeExcess cut order x t ρ r) =
      (∑ x : NativeHistory order L depth, (nativeHistoryLaw order L depth).mass x *
        nativePrefixPurity cut order x t ρ) - 1 / ((Fintype.card (Basis H) : ℝ) * r) := by
    simp only [nativeExcess, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (nativeHistoryLaw order L depth).total, one_mul]
  rw [hmean]
  linarith

/-- Finite tail under the actual original retained native-history law.
The actual reference dimension r is retained. delta=1 gives p>2/(br);
smaller positive delta records the exact fixed-grid margin cost. -/
theorem native_purity_tail (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) <
        nativePrefixPurity cut order x t σ.marginalRight) ≤
      ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ) /
          (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis W) : ℝ) *
          nativeRate (W := W) ^ L) / δ := by
  let r : ℝ := Fintype.card (Basis E)
  let b : ℝ := Fintype.card (Basis H)
  let a : ℝ := Fintype.card (Basis R)
  let D : ℝ := Fintype.card (Basis W)
  have hr : 1 ≤ r := by
    change 1 ≤ (Fintype.card (Basis E) : ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis E))
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hb0 : 0 < b := by
    change 0 < (Fintype.card (Basis H) : ℝ)
    exact_mod_cast Fintype.card_pos (α := Basis H)
  have ha0 : 0 < a := by
    change 0 < (Fintype.card (Basis R) : ℝ)
    exact_mod_cast Fintype.card_pos (α := Basis R)
  let threshold : ℝ := δ / (b * r)
  have hthreshold : 0 < threshold := div_pos hδ (mul_pos hb0 hr0)
  let X (x : NativeHistory order L depth) : ℝ := nativeExcess cut order x t σ.marginalRight r
  have hmarkov := finite_union_markov (T := Unit) (nativeHistoryLaw order L depth)
    (fun x _ => X x) (fun _ => 1 / a + (D / r) * nativeRate (W := W) ^ L)
    (fun x _ => nativeExcess_nonneg cut order x t σ hσ)
    (fun _ => nativeExcess_mean_le cut order L depth t ht σ.marginalRight r hr hp)
    threshold hthreshold
  have hmarkov' : eventMass (nativeHistoryLaw order L depth) (fun x => threshold ≤ X x) ≤
      (1 / a + (D / r) * nativeRate (W := W) ^ L) / threshold := by
    simpa only [exists_const, Fintype.sum_unique] using hmarkov
  have hsubset (x : NativeHistory order L depth) :
      (1 + δ) / (b * r) < nativePrefixPurity cut order x t σ.marginalRight →
        threshold ≤ X x := by
    intro hx
    dsimp [threshold, X, nativeExcess]
    rw [add_div] at hx
    linarith
  have hevent := finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ hsubset
  have halg : (1 / a + (D / r) * nativeRate (W := W) ^ L) / threshold =
      (b * r / a + b * D * nativeRate (W := W) ^ L) / δ := by
    dsimp [threshold]
    field_simp [ne_of_gt ha0, ne_of_gt hb0, ne_of_gt hr0, ne_of_gt hδ]
  exact hevent.trans (hmarkov'.trans_eq halg)

/-- One-bit raw purity threshold, without a silent change of tolerance. -/
theorem native_purity_onebit_tail (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ)) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      2 / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) <
        nativePrefixPurity cut order x t σ.marginalRight) ≤
      (Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ) /
          (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis W) : ℝ) *
          nativeRate (W := W) ^ L := by
  simpa only [one_add_one_eq_two, div_one] using
    native_purity_tail cut order L depth t ht σ hσ hp 1 zero_lt_one

end ActualExcess

section Dimensions

/-- Integer exponents retain the late-cut decay; natural subtraction would
incorrectly truncate N+ell-2t at zero. -/
theorem qubit_tail_algebra (N ell t : ℕ) (ht : t ≤ N) (q δ : ℝ)
    (hδ : 0 < δ) (hq : q ≤ (2 : ℝ) ^ (-5 * (N : ℤ))) :
    (((2 : ℝ) ^ (N-t) * (2 : ℝ) ^ ell / (2 : ℝ) ^ t +
      (2 : ℝ) ^ (N-t) * (2 : ℝ) ^ N * q) / δ) ≤
      ((2 : ℝ) ^ ((N : ℤ) + (ell : ℤ) - 2 * (t : ℤ)) +
        (2 : ℝ) ^ (-3 * (N : ℤ))) / δ := by
  have hzero : (2 : ℝ) ≠ 0 := by norm_num
  have hfirst : (2 : ℝ) ^ (N-t) * (2 : ℝ) ^ ell / (2 : ℝ) ^ t =
      (2 : ℝ) ^ ((N : ℤ) + (ell : ℤ) - 2 * (t : ℤ)) := by
    rw [← pow_add]
    have he : (2 : ℝ) ^ ((N-t)+ell) / (2 : ℝ) ^ t =
        (2 : ℝ) ^ ((((N-t)+ell : ℕ) : ℤ) - (t : ℤ)) := by
      rw [zpow_sub₀ hzero, zpow_natCast, zpow_natCast]
    rw [he]
    congr 1
    omega
  have herror : (2 : ℝ) ^ (N-t) * (2 : ℝ) ^ N * q ≤
      (2 : ℝ) ^ (-3 * (N : ℤ)) := by
    calc
      _ ≤ (2 : ℝ) ^ (N-t) * (2 : ℝ) ^ N * (2 : ℝ) ^ (-5 * (N : ℤ)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (2 : ℝ) ^ (((N-t : ℕ) : ℤ) + (N : ℤ) - 5 * (N : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (N-t), ← zpow_natCast (2 : ℝ) N,
          ← zpow_add₀ hzero, ← zpow_add₀ hzero]
        congr 1
      _ ≤ (2 : ℝ) ^ (-3 * (N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_right (by rw [hfirst]; linarith) hδ.le

variable {W E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype E] [DecidableEq E] {n : ℕ}

/-- Actual original physical clock t, N=n+1 and ell=the retained reference
wire count. The rate is the actual constructed native norm, not a field. -/
theorem native_qubit_purity_tail (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n → ℕ) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hq : nativeRate (W := W) ^ L ≤ (2 : ℝ) ^ (-5 * ((n+1 : ℕ) : ℤ))) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) / ((Fintype.card (Basis (Hole order t)) : ℝ) *
        (Fintype.card (Basis E) : ℝ)) <
        nativePrefixPurity (physicalCut order t) order x t σ.marginalRight) ≤
      ((2 : ℝ) ^ (((n+1 : ℕ) : ℤ) + (Fintype.card E : ℤ) - 2 * (t : ℤ)) +
        (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) / δ := by
  have h := native_purity_tail (physicalCut order t) order L depth t ht0 σ hσ hp δ hδ
  have hW : Fintype.card W = n+1 := by simpa using Fintype.card_congr order
  have ha : (Fintype.card (Basis (Radiation order t)) : ℝ) = (2 : ℝ) ^ t := by
    simp [Basis, Qubit, radiation_card order t ht]
  have hb : (Fintype.card (Basis (Hole order t)) : ℝ) = (2 : ℝ) ^ (n+1-t) := by
    simp [Basis, Qubit, hole_card order t]
  have hD : (Fintype.card (Basis W) : ℝ) = (2 : ℝ) ^ (n+1) := by
    simp [Basis, Qubit, hW]
  have hr : (Fintype.card (Basis E) : ℝ) = (2 : ℝ) ^ Fintype.card E := by
    simp [Basis, Qubit]
  have halg := qubit_tail_algebra (n+1) (Fintype.card E) t ht
    (nativeRate (W := W) ^ L) δ hδ hq
  rw [← ha, ← hb, ← hD, ← hr] at halg
  exact h.trans halg

end Dimensions

section ActualConditioned

variable {D F Z R H : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

/-- Actual conditioned classical source, r=1, without preparation premises. -/
theorem native_classical_purity_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (d : D → Bool) (f : F → Bool) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) / (Fintype.card (Basis H) : ℝ) < nativePrefixPurity cut order x t
        (classicalScheduleInitial (Z := Z) d f).marginalRight) ≤
      ((Fintype.card (Basis H) : ℝ) / (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) *
          (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
            nativeRate (W := ClassicalWires D F Z) ^ L) / δ := by
  have h := native_purity_tail cut order L depth t ht
    (classicalScheduleInitial (Z := Z) d f) (classicalScheduleInitial_pure d f)
    (by simpa [Basis, Qubit] using classical_original_physical_purity (Z := Z) d f) δ hδ
  simpa only [Basis, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, mul_one] using h

/-- Actual conditioned quantum source, r=2^m, with Ref retained. -/
theorem native_quantum_purity_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (f : F → Bool) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      (1 + δ) / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ)) <
        nativePrefixPurity cut order x t
          (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight) ≤
      (((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ) /
          (Fintype.card (Basis R) : ℝ)) +
        (Fintype.card (Basis H) : ℝ) *
          (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
            nativeRate (W := ClassicalWires D F Z) ^ L) / δ := by
  exact native_purity_tail cut order L depth t ht
    (quantumScheduleInitial (D := D) (Z := Z) f) (quantumScheduleInitial_pure f)
    (by simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f) δ hδ

end ActualConditioned

section OriginalFormationLaw

variable {W F : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype F] [DecidableEq F] {n : ℕ}

/-- Original independent uniform formation catalogue and ONE retained native
history. Formation is conditioned before purity, and only then sampled. -/
def formationHistoryLaw (order : W ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ) :
    FiniteLaw ((F → Bool) × NativeHistory order L depth) := FiniteLaw.uniform _

theorem formationHistoryLaw_mass (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n → ℕ) (x : (F → Bool) × NativeHistory order L depth) :
    (formationHistoryLaw (F := F) order L depth).mass x =
      (FiniteLaw.uniform (F → Bool)).mass x.1 * (nativeHistoryLaw order L depth).mass x.2 := by
  simp only [formationHistoryLaw, nativeHistoryLaw, FiniteLaw.uniform,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

theorem formation_event_mass (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n → ℕ) (Q : (F → Bool) × NativeHistory order L depth → Prop) :
    eventMass (formationHistoryLaw (F := F) order L depth) Q =
      ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        eventMass (nativeHistoryLaw order L depth) (fun x => Q (f,x)) := by
  classical
  unfold eventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [formationHistoryLaw_mass]
  by_cases h : Q (f,x) <;> simp [h]

end OriginalFormationLaw

section OriginalFormationTails

variable {D F Z R H : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

/-- The original uniform formation prior preserves the same classical tail;
purity is evaluated per conditioned formation member, not after mixing. -/
theorem native_classical_formation_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (d : D → Bool) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (formationHistoryLaw (F := F) order L depth) (fun x =>
      (1 + δ) / (Fintype.card (Basis H) : ℝ) < nativePrefixPurity cut order x.2 t
        (classicalScheduleInitial (Z := Z) d x.1).marginalRight) ≤
      ((Fintype.card (Basis H) : ℝ) / (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) *
          (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
            nativeRate (W := ClassicalWires D F Z) ^ L) / δ := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        (((Fintype.card (Basis H) : ℝ) / (Fintype.card (Basis R) : ℝ) +
          (Fintype.card (Basis H) : ℝ) *
            (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
              nativeRate (W := ClassicalWires D F Z) ^ L) / δ) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left
        (native_classical_purity_tail cut order L depth t ht d f δ hδ)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

/-- The original uniform formation prior preserves the same quantum tail,
with the diary reference r retained and no catalogue-size union factor. -/
theorem native_quantum_formation_tail (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (t : ℕ) (ht : 0 < t) (δ : ℝ) (hδ : 0 < δ) :
    eventMass (formationHistoryLaw (F := F) order L depth) (fun x =>
      (1 + δ) / ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ)) <
        nativePrefixPurity cut order x.2 t
          (quantumScheduleInitial (D := D) (Z := Z) x.1).marginalRight) ≤
      (((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ) /
          (Fintype.card (Basis R) : ℝ)) +
        (Fintype.card (Basis H) : ℝ) *
          (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
            nativeRate (W := ClassicalWires D F Z) ^ L) / δ := by
  rw [formation_event_mass]
  calc
    _ ≤ ∑ f : F → Bool, (FiniteLaw.uniform (F → Bool)).mass f *
        ((((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis D) : ℝ) /
            (Fintype.card (Basis R) : ℝ)) +
          (Fintype.card (Basis H) : ℝ) *
            (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ) *
              nativeRate (W := ClassicalWires D F Z) ^ L) / δ) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_left
        (native_quantum_purity_tail cut order L depth t ht f δ hδ)
        ((FiniteLaw.uniform (F → Bool)).nonneg f)
    _ = _ := by rw [← Finset.sum_mul, (FiniteLaw.uniform (F → Bool)).total, one_mul]

end OriginalFormationTails

section EntropyBridge

variable {W R H E : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E] {n : ℕ}

/-- The actual marginal Rényi-2 observable on the same retained source. -/
def nativePrefixRenyiTwo (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) : ℝ :=
  renyiTwoBits (((nativePrefixDensity order x t ρ).reindex (cutBasisEquiv cut)).marginalRight)

theorem nativePrefixRenyiTwo_log (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) :
    nativePrefixRenyiTwo cut order x t ρ =
      -Real.log (nativePrefixPurity cut order x t ρ) / Real.log 2 := by
  rw [nativePrefixRenyiTwo, renyiTwoBits_eq_purity]
  rfl

/-- Exact-direction return from a real entropy gap to the actual purity tail.
The threshold is log2(br)-log2(1+delta), with delta visible. -/
theorem native_entropy_to_purity (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n → ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hgap : nativePrefixRenyiTwo cut order x t ρ <
      Real.log ((Fintype.card (Basis H) : ℝ) * r) / Real.log 2 -
        Real.log (1 + δ) / Real.log 2) :
    (1 + δ) / ((Fintype.card (Basis H) : ℝ) * r) < nativePrefixPurity cut order x t ρ := by
  have hb : 0 < (Fintype.card (Basis H) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Basis H)
  have hbr := mul_pos hb hr
  have hnum : 0 < 1 + δ := by linarith
  have hp : 0 < nativePrefixPurity cut order x t ρ := purity_pos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [nativePrefixRenyiTwo_log] at hgap
  have hgap' : -Real.log (nativePrefixPurity cut order x t ρ) / Real.log 2 <
      (Real.log ((Fintype.card (Basis H) : ℝ) * r) - Real.log (1 + δ)) / Real.log 2 := by
    simpa only [sub_div] using hgap
  have hlog := (div_lt_div_iff_of_pos_right hlog2).mp hgap'
  have hlog' : Real.log ((1 + δ) / ((Fintype.card (Basis H) : ℝ) * r)) <
      Real.log (nativePrefixPurity cut order x t ρ) := by
    rw [Real.log_div (ne_of_gt hnum) (ne_of_gt hbr)]
    linarith
  exact (Real.log_lt_log_iff (div_pos hnum hbr) hp).mp hlog'

/-- Actual finite Rényi-2 nonsaturation tail at the explicit raw margin.
No persistence or first-hitting-time claim is needed for this endpoint. -/
theorem native_entropy_tail (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      nativePrefixRenyiTwo cut order x t σ.marginalRight <
        Real.log ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) / Real.log 2 -
          Real.log (1 + δ) / Real.log 2) ≤
      ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ) /
          (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis W) : ℝ) *
          nativeRate (W := W) ^ L) / δ := by
  have hr : 0 < (Fintype.card (Basis E) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Basis E)
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun x hx => native_entropy_to_purity cut order x t σ.marginalRight _ δ hr hδ hx)).trans
      (native_purity_tail cut order L depth t ht σ hσ hp δ hδ)

/-- Original qubit-clock Rényi-2 tail at a sufficient declared native depth.
The event is the ACTUAL entropy threshold N-t+ell-log2(1+delta); the
negative exponent in the bound remains an integer exponent. -/
theorem native_qubit_entropy_tail (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n → ℕ) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hq : nativeRate (W := W) ^ L ≤ (2 : ℝ) ^ (-5 * ((n+1 : ℕ) : ℤ))) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      nativePrefixRenyiTwo (physicalCut order t) order x t σ.marginalRight <
        ((n+1-t+Fintype.card E : ℕ) : ℝ) - Real.log (1 + δ) / Real.log 2) ≤
      ((2 : ℝ) ^ (((n+1 : ℕ) : ℤ) + (Fintype.card E : ℤ) - 2 * (t : ℤ)) +
        (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ))) / δ := by
  have hr : 0 < (Fintype.card (Basis E) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Basis E)
  have hdim : (Fintype.card (Basis (Hole order t)) : ℝ) *
      (Fintype.card (Basis E) : ℝ) = (2 : ℝ) ^ (n+1-t+Fintype.card E) := by
    simp [Basis, Qubit, hole_card order t, pow_add]
  have hlogdim : Real.log ((Fintype.card (Basis (Hole order t)) : ℝ) *
      (Fintype.card (Basis E) : ℝ)) / Real.log 2 =
        ((n+1-t+Fintype.card E : ℕ) : ℝ) := by
    rw [hdim, Real.log_pow]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  have hsubset (x : NativeHistory order L depth)
      (hx : nativePrefixRenyiTwo (physicalCut order t) order x t σ.marginalRight <
        ((n+1-t+Fintype.card E : ℕ) : ℝ) - Real.log (1 + δ) / Real.log 2) :
      (1 + δ) / ((Fintype.card (Basis (Hole order t)) : ℝ) *
        (Fintype.card (Basis E) : ℝ)) <
          nativePrefixPurity (physicalCut order t) order x t σ.marginalRight := by
    apply native_entropy_to_purity (physicalCut order t) order x t σ.marginalRight
      (Fintype.card (Basis E)) δ hr hδ
    simpa only [hlogdim] using hx
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ hsubset).trans
    (native_qubit_purity_tail order L depth t ht0 ht σ hσ hp δ hδ hq)

/-- The exact one-bit event p>2/(br), in the original unrounded Rényi-2
readout, with the actual finite-depth native error. -/
theorem native_qubit_onebit_entropy_tail (order : W ≃ Fin (n+1)) (L : ℕ)
    (depth : Fin n → ℕ) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ n+1)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (hq : nativeRate (W := W) ^ L ≤ (2 : ℝ) ^ (-5 * ((n+1 : ℕ) : ℤ))) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      nativePrefixRenyiTwo (physicalCut order t) order x t σ.marginalRight <
        ((n+1-t+Fintype.card E : ℕ) : ℝ) - 1) ≤
      (2 : ℝ) ^ (((n+1 : ℕ) : ℤ) + (Fintype.card E : ℤ) - 2 * (t : ℤ)) +
        (2 : ℝ) ^ (-3 * ((n+1 : ℕ) : ℤ)) := by
  have hlog : Real.log (1 + (1 : ℝ)) / Real.log 2 = 1 := by
    norm_num [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  simpa only [hlog, div_one] using
    native_qubit_entropy_tail order L depth t ht0 ht σ hσ hp 1 zero_lt_one hq

/-- Positive raw margin corresponding to reducing the one-bit tolerance by
half a fixed grid width. No rounding convention is silently substituted. -/
def gridMargin (grid : ℝ) : ℝ := Real.exp ((1 - grid / 2) * Real.log 2) - 1

theorem gridMargin_pos (grid : ℝ) (hgrid : grid < 2) : 0 < gridMargin grid := by
  unfold gridMargin
  apply sub_pos.mpr
  apply Real.one_lt_exp_iff.mpr
  exact mul_pos (by linarith) (Real.log_pos (by norm_num))

theorem gridMargin_log (grid : ℝ) :
    Real.log (1 + gridMargin grid) / Real.log 2 = 1 - grid / 2 := by
  have he : 1 + gridMargin grid = Real.exp ((1 - grid / 2) * Real.log 2) := by
    unfold gridMargin
    ring
  rw [he, Real.log_exp]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- Explicit factor 1/delta for the raw margin needed by a fixed-grid
rounding error of grid/2. The raw event is stated exactly; no quantizer is
silently identified with the unrounded entropy. -/
theorem native_grid_margin_tail (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (σ : Density (Basis W × Basis E)) (hσ : HasPureKet σ)
    (hp : purity σ.marginalRight = 1 / (Fintype.card (Basis E) : ℝ))
    (grid : ℝ) (hgrid : grid < 2) :
    eventMass (nativeHistoryLaw order L depth) (fun x =>
      nativePrefixRenyiTwo cut order x t σ.marginalRight <
        Real.log ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) / Real.log 2 -
          1 + grid / 2) ≤
      ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ) /
          (Fintype.card (Basis R) : ℝ) +
        (Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis W) : ℝ) *
          nativeRate (W := W) ^ L) / gridMargin grid := by
  have h := native_entropy_tail cut order L depth t ht σ hσ hp
    (gridMargin grid) (gridMargin_pos grid hgrid)
  rw [gridMargin_log] at h
  have halg : Real.log ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) /
      Real.log 2 - 1 + grid / 2 =
      Real.log ((Fintype.card (Basis H) : ℝ) * (Fintype.card (Basis E) : ℝ)) /
        Real.log 2 - (1 - grid / 2) := by ring
  rw [halg]
  exact h

end EntropyBridge

#print axioms nativeExcess_nonneg
#print axioms nativeExcess_mean_le
#print axioms native_purity_tail
#print axioms native_purity_onebit_tail
#print axioms qubit_tail_algebra
#print axioms native_qubit_purity_tail
#print axioms native_classical_purity_tail
#print axioms native_quantum_purity_tail
#print axioms formationHistoryLaw_mass
#print axioms formation_event_mass
#print axioms native_classical_formation_tail
#print axioms native_quantum_formation_tail
#print axioms nativePrefixRenyiTwo_log
#print axioms native_entropy_to_purity
#print axioms native_entropy_tail
#print axioms native_qubit_entropy_tail
#print axioms native_qubit_onebit_entropy_tail
#print axioms gridMargin_pos
#print axioms gridMargin_log
#print axioms native_grid_margin_tail

end SixBirdsBH.Limits.NativeSaturationReturn
