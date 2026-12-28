import SixBirdsBH.Replica.Gravitational.WallChartNativeCactusEval
import SixBirdsBH.Replica.Gravitational.PinchSeparation

/-!
# M4B.3 Native Cactus Expansion of `synchronizedTrace` and `Pinch.state`

Completes the exact algebraic-to-analytic bridge from `WallChartNativeCactusEval` to the
`RootedCactus` expansion of `synchronizedTrace` and `Pinch.state`:
1. **Section 1 — Cyclic rotation invariance & `baWord → connectedBCoeff`:**
   Proves `fpfCrossWeight_conj_rotL`, `fpfMixedWickSumB_inl_append_eq_append_inl`, and
   `fpfMixedWickSumB_baWord_connected_eq_connectedBCoeff`.
2. **Section 2 — `connectedBCoeff` as a `qLaw^r` integral of `nativeBCumulantDensity`:**
   Proves `integral_nativeBCumulantDensity_mul_prod_qHermite` and
   `sum_openLeg_connectedBCoeff_eq_integral`.
3. **Section 3 — `condExpPoly` right-append factorization & outer-block decomposition:**
   Proves `ae_eq_of_integral_qHermite_eq`, `condExpPoly_append_inl_ae`, and
   `synchronizedTrace_abWord_outerBlock_decomp`.
4. **Section 4 — Exact `RootedCactus` expansion:**
   Defines `nativeCactusCondFn` and `nativeCactusVal` for general cumulant density families `c`,
   and proves by strong induction on `k`:
   - `condExpPoly_abWord_ae_eq_sum_cactus`
   - `synchronizedTrace_abPoly_eq_sum_cactus`
   - `pinch_state_polyFieldWord_eq_sum_cactus`
-/

noncomputable section

open Classical Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate

open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallChart
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallChart

set_option maxHeartbeats 1200000

local instance {N : ℕ} : Fintype (FpfInvolution N) := by
  unfold FpfInvolution; infer_instance

private abbrev genB2S : SynchronizedAlgebra 2 := FreeAlgebra.ι ℝ (1 : Fin 2)

/-! ### Section 1: Cyclic rotation invariance & `baWord → connectedBCoeff` -/

section CyclicRotation

/-- Conjugate a fixed-point-free involution by an equivalence `σ : Fin N ≃ Fin M`. -/
def conjFpf {N M : ℕ} (σ : Fin N ≃ Fin M) (f : FpfInvolution N) : FpfInvolution M :=
  ⟨fun y => σ (f.val (σ.symm y)),
   fun y => by simp [f.property.1],
   fun y h => f.property.2 (σ.symm y) (σ.injective (by simpa using h))⟩

@[simp] theorem conjFpf_apply {N M : ℕ} (σ : Fin N ≃ Fin M) (f : FpfInvolution N) (y : Fin M) :
    (conjFpf σ f).val y = σ (f.val (σ.symm y)) := rfl

def conjFpfEquiv {N M : ℕ} (σ : Fin N ≃ Fin M) : FpfInvolution N ≃ FpfInvolution M where
  toFun := conjFpf σ
  invFun := conjFpf σ.symm
  left_inv f := Subtype.ext (funext fun x => by simp)
  right_inv g := Subtype.ext (funext fun y => by simp)

/-- Cyclic left shift by 1 on `Fin N` (`0 ↦ N - 1`, `k + 1 ↦ k`). -/
def rotL (N : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun x := if hx : x.val = 0 then ⟨N - 1, by omega⟩ else ⟨x.val - 1, by omega⟩
  invFun x := if hx : x.val + 1 = N then ⟨0, hN⟩ else ⟨x.val + 1, by omega⟩
  left_inv x := by
    dsimp only
    by_cases hx : x.val = 0
    · rw [dif_pos hx]; simp only [Nat.sub_add_cancel hN, ↓reduceDIte]; exact Fin.ext hx.symm
    · rw [dif_neg hx]; have hne : x.val - 1 + 1 ≠ N := by have := x.isLt; omega
      rw [dif_neg hne]; exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    dsimp only
    by_cases hx : x.val + 1 = N
    · rw [dif_pos hx]; simp only [↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg hx]; have hne : x.val + 1 ≠ 0 := by omega
      rw [dif_neg hne]; exact Fin.ext (by dsimp only; omega)

theorem rotL_val {N : ℕ} (hN : 0 < N) (x : Fin N) :
    (rotL N hN x).val = if x.val = 0 then N - 1 else x.val - 1 := by
  change (if hx : x.val = 0 then (⟨N - 1, by omega⟩ : Fin N) else ⟨x.val - 1, by omega⟩).val = _
  split_ifs <;> rfl

theorem rotL_symm_val {N : ℕ} (hN : 0 < N) (x : Fin N) :
    ((rotL N hN).symm x).val = if x.val + 1 = N then 0 else x.val + 1 := by
  change (if hx : x.val + 1 = N then (⟨0, hN⟩ : Fin N) else ⟨x.val + 1, by omega⟩).val = _
  split_ifs <;> rfl

/-- Single-step cyclic rotation preserves `fpfCrossWeight` for any symmetric `Q` and color-matching `f`. -/
theorem fpfCrossWeight_conj_rotL {N c : ℕ} (hN : 0 < N) (Q : Fin c → Fin c → ℝ)
    (hQsymm : ∀ a b, Q a b = Q b a) (col : Fin N → Fin c)
    (f : FpfInvolution N) (hf : fpfMatches col f) :
    fpfCrossWeight Q (col ∘ (rotL N hN).symm) (conjFpf (rotL N hN) f) =
      fpfCrossWeight Q col f := by
  let σ := rotL N hN
  let g := conjFpf σ f
  let S : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2 ∧ p.2 < f.val p.1 ∧ f.val p.1 < f.val p.2
  let T : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2 ∧ p.2 < g.val p.1 ∧ g.val p.1 < g.val p.2
  have hprod_eq : ∀ (h : FpfInvolution N) (col' : Fin N → Fin c),
      fpfCrossWeight Q col' h =
        ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin N × Fin N => p.1 < p.2 ∧ p.2 < h.val p.1 ∧ h.val p.1 < h.val p.2),
          Q (col' p.1) (col' p.2) := by
    intro h col'
    unfold fpfCrossWeight
    rw [← Finset.prod_product', ← Finset.prod_filter]
  rw [hprod_eq g (col ∘ σ.symm), hprod_eq f col]
  symm
  -- Explicit bijection `Φ : S → T`: if `p.1.val = 0` swap to `(σ p.2, σ (f p.1))`, else `(σ p.1, σ p.2)`!
  let Φ : Fin N × Fin N → Fin N × Fin N := fun p =>
    if p.1.val = 0 then (σ p.2, σ (f.val p.1)) else (σ p.1, σ p.2)
  have hσ_val := rotL_val hN
  have hσs_val := rotL_symm_val hN
  refine Finset.prod_nbij Φ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h12, h2f1, hf1f2⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    dsimp only [Φ]
    by_cases hp0 : p.1.val = 0
    · rw [if_pos hp0]
      have hg1 : g.val (σ p.2) = σ (f.val p.2) := by simp [g]
      have hg2 : g.val (σ (f.val p.1)) = σ p.1 := by simp [g, f.property.1]
      rw [hg1, hg2]
      have hv1 := hσ_val p.1; have hv2 := hσ_val p.2
      have hvf1 := hσ_val (f.val p.1); have hvf2 := hσ_val (f.val p.2)
      simp only [Fin.lt_def] at h12 h2f1 hf1f2 ⊢
      rw [hv1, hv2, hvf1, hvf2]; split_ifs <;> omega
    · rw [if_neg hp0]
      have hg1 : g.val (σ p.1) = σ (f.val p.1) := by simp [g]
      have hg2 : g.val (σ p.2) = σ (f.val p.2) := by simp [g]
      rw [hg1, hg2]
      have hv1 := hσ_val p.1; have hv2 := hσ_val p.2
      have hvf1 := hσ_val (f.val p.1); have hvf2 := hσ_val (f.val p.2)
      simp only [Fin.lt_def] at h12 h2f1 hf1f2 ⊢
      rw [hv1, hv2, hvf1, hvf2]; split_ifs <;> omega
  · intro p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨h12₁, h2f1₁, hf1f2₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    obtain ⟨h12₂, h2f1₂, hf1f2₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    dsimp only [Φ] at hEq
    by_cases h0₁ : p₁.1.val = 0 <;> by_cases h0₂ : p₂.1.val = 0
    · rw [if_pos h0₁, if_pos h0₂] at hEq
      have hp1 : p₁.1 = p₂.1 := Fin.ext (by omega)
      have hp2 : p₁.2 = p₂.2 := σ.injective (congrArg Prod.fst hEq)
      exact Prod.ext hp1 hp2
    · rw [if_pos h0₁, if_neg h0₂] at hEq
      -- Then `σ (f p₁.1) = σ p₂.2`, so `f p₁.1 = p₂.2`, hence `g (σ p₂.2) = σ p₁.1 = N - 1`, contradicting `g (σ p₂.2) = σ (f p₂.2) < N - 1`!
      have hfst : p₁.2 = p₂.1 := σ.injective (congrArg Prod.fst hEq)
      have hsnd : f.val p₁.1 = p₂.2 := σ.injective (congrArg Prod.snd hEq)
      have hfp2 : f.val p₂.2 = p₁.1 := by rw [← hsnd, f.property.1]
      simp only [Fin.lt_def] at h12₂ h2f1₂ hf1f2₂
      have : p₁.1.val = (f.val p₂.2).val := congrArg Fin.val hfp2.symm
      omega
    · rw [if_neg h0₁, if_pos h0₂] at hEq
      have hsnd : p₁.2 = f.val p₂.1 := σ.injective (congrArg Prod.snd hEq)
      have hfp1 : f.val p₁.2 = p₂.1 := by rw [hsnd, f.property.1]
      simp only [Fin.lt_def] at h12₁ h2f1₁ hf1f2₁
      have : p₂.1.val = (f.val p₁.2).val := congrArg Fin.val hfp1.symm
      omega
    · rw [if_neg h0₁, if_neg h0₂] at hEq
      exact Prod.ext (σ.injective (congrArg Prod.fst hEq)) (σ.injective (congrArg Prod.snd hEq))
  · intro q' hq'
    obtain ⟨h12, h2g1, hg1g2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
    have hq1_lt : q'.1.val < N := q'.1.isLt
    have hq2_lt : q'.2.val < N := q'.2.isLt
    have hg1_lt : (g.val q'.1).val < N := (g.val q'.1).isLt
    have hg2_lt : (g.val q'.2).val < N := (g.val q'.2).isLt
    simp only [Fin.lt_def] at h12 h2g1 hg1g2
    by_cases htop : (g.val q'.2).val + 1 = N
    · -- Preimage is `(⟨0, hN⟩, σ.symm q'.1)`!
      let p : Fin N × Fin N := (⟨0, hN⟩, σ.symm q'.1)
      have hp0 : σ.symm (g.val q'.2) = ⟨0, hN⟩ := Fin.ext (by rw [hσs_val, if_pos htop])
      have hfp1 : f.val p.1 = σ.symm q'.2 := by
        dsimp only [p]; rw [← hp0]; simp [g, f.property.1]
      have hfp2 : f.val p.2 = σ.symm (g.val q'.1) := by
        dsimp only [p]; simp [g]
      have hp_mem : p ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [hfp1, hfp2]
        have hs1 := hσs_val q'.1; have hs2 := hσs_val q'.2; have hsg1 := hσs_val (g.val q'.1)
        simp only [Fin.lt_def, p]
        rw [hs1, hs2, hsg1]; split_ifs <;> omega
      refine ⟨p, Finset.mem_coe.mpr hp_mem, ?_⟩
      dsimp only [Φ, p]; rw [if_pos rfl, hfp1]; simp
    · -- Preimage is `(σ.symm q'.1, σ.symm q'.2)`!
      let p : Fin N × Fin N := (σ.symm q'.1, σ.symm q'.2)
      have hfp1 : f.val p.1 = σ.symm (g.val q'.1) := by dsimp only [p]; simp [g]
      have hfp2 : f.val p.2 = σ.symm (g.val q'.2) := by dsimp only [p]; simp [g]
      have hp_mem : p ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [hfp1, hfp2]
        have hs1 := hσs_val q'.1; have hs2 := hσs_val q'.2
        have hsg1 := hσs_val (g.val q'.1); have hsg2 := hσs_val (g.val q'.2)
        simp only [Fin.lt_def, p]
        rw [hs1, hs2, hsg1, hsg2]; split_ifs <;> omega
      refine ⟨p, Finset.mem_coe.mpr hp_mem, ?_⟩
      have hp1_ne : p.1.val ≠ 0 := by
        dsimp only [p]; rw [hσs_val]; split_ifs <;> omega
      dsimp only [Φ]; rw [if_neg hp1_ne]; dsimp only [p]; simp
  · intro p _
    dsimp only [Φ]
    by_cases hp0 : p.1.val = 0
    · rw [if_pos hp0]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hf p.1, hQsymm]
    · rw [if_neg hp0]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Iterated cyclic left shift by `m` positions on `Fin N`. -/
def rotPow (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N ≃ Fin N :=
  (rotL N hN) ^ m

theorem rotPow_zero {N : ℕ} (hN : 0 < N) : rotPow N hN 0 = Equiv.refl (Fin N) := rfl

theorem rotPow_succ {N : ℕ} (hN : 0 < N) (m : ℕ) :
    rotPow N hN (m + 1) = (rotPow N hN m).trans (rotL N hN) := by
  unfold rotPow
  rw [pow_succ']
  ext x; rfl

theorem rotPow_val {N : ℕ} (hN : 0 < N) (m : ℕ) (hm : m ≤ N) (x : Fin N) :
    (rotPow N hN m x).val = if x.val < m then N - m + x.val else x.val - m := by
  induction m generalizing x with
  | zero =>
    rw [rotPow_zero]; simp
  | succ k ih =>
    rw [rotPow_succ, Equiv.trans_apply, rotL_val, ih (by omega) x]
    split_ifs <;> have := x.isLt <;> omega

theorem fpfCrossWeight_conj_rotPow {N c : ℕ} (hN : 0 < N) (Q : Fin c → Fin c → ℝ)
    (hQsymm : ∀ a b, Q a b = Q b a) (col : Fin N → Fin c)
    (f : FpfInvolution N) (hf : fpfMatches col f) (m : ℕ) :
    fpfCrossWeight Q (col ∘ (rotPow N hN m).symm) (conjFpf (rotPow N hN m) f) =
      fpfCrossWeight Q col f := by
  induction m with
  | zero =>
    unfold rotPow; simp [conjFpf, fpfCrossWeight]
  | succ k ih =>
    have hstep := fpfCrossWeight_conj_rotL hN Q hQsymm (col ∘ (rotPow N hN k).symm)
      (conjFpf (rotPow N hN k) f) (fun y => by
        simp only [Function.comp_apply, conjFpf_apply, Equiv.symm_apply_apply]
        exact hf ((rotPow N hN k).symm y))
    have hcomp_col : (col ∘ (rotPow N hN k).symm) ∘ (rotL N hN).symm = col ∘ (rotPow N hN (k + 1)).symm := by
      funext y; simp [rotPow_succ]
    have hcomp_f : conjFpf (rotL N hN) (conjFpf (rotPow N hN k) f) = conjFpf (rotPow N hN (k + 1)) f := by
      apply Subtype.ext; funext y; simp [rotPow_succ]
    rw [hcomp_col, hcomp_f] at hstep
    exact hstep.trans ih

/-- Moving a single leading `A`-block `Sum.inl m` to the tail of ANY mixed word `ws` preserves
`fpfMixedWickSumB q _ P` for EVERY `B`-involution predicate `P`! -/
theorem fpfMixedWickSumB_inl_append_eq_append_inl (q : ℝ) (m : ℕ) (ws : List (ℕ ⊕ Unit))
    (P : FpfInvolution (bCount ws) → Prop) :
    have h1 : bCount (Sum.inl m :: ws) = bCount ws := by
      have hs : Sum.inl m :: ws = [Sum.inl m] ++ ws := rfl
      rw [hs, bCount_append, bCount_inl, zero_add]
    have h2 : bCount (ws ++ [Sum.inl m]) = bCount ws := by
      rw [bCount_append, bCount_inl, add_zero]
    fpfMixedWickSumB q (Sum.inl m :: ws) (fun h => P (castFpf h1 h)) =
      fpfMixedWickSumB q (ws ++ [Sum.inl m]) (fun h => P (castFpf h2 h)) := by
  classical
  intro h1 h2
  let w₁ : List (ℕ ⊕ Unit) := Sum.inl m :: ws
  let w₂ : List (ℕ ⊕ Unit) := ws ++ [Sum.inl m]
  have hlen1 : mixedLen w₁ = m + mixedLen ws := rfl
  have hlen2 : mixedLen w₂ = mixedLen ws + m := by simp [w₂, mixedLen_append, mixedLen]
  have hlen_eq : mixedLen w₁ = mixedLen w₂ := by omega
  by_cases hN0 : mixedLen w₁ = 0
  · -- Both words have length 0
    have hN0' : mixedLen w₂ = 0 := by omega
    unfold fpfMixedWickSumB
    refine Fintype.sum_equiv (castFpf hlen_eq) _ _ fun f => ?_
    have hm1 : fpfMatches (mixedColor w₁) f := fun i => Fin.elim0 (i.cast hN0)
    have hm2 : fpfMatches (mixedColor w₂) (castFpf hlen_eq f) := fun i => Fin.elim0 (i.cast hN0')
    rw [dif_pos hm1, dif_pos hm2]
    have hni1 : noIntraMixed w₁ f := fun i => Fin.elim0 (i.cast hN0)
    have hni2 : noIntraMixed w₂ (castFpf hlen_eq f) := fun i => Fin.elim0 (i.cast hN0')
    have hbc0 : bCount ws = 0 := by
      have : bCount ws ≤ mixedLen ws := by
        unfold bCount bPosSet; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    have hrest : castFpf h1 (bRestriction w₁ f hm1) = castFpf h2 (bRestriction w₂ (castFpf hlen_eq f) hm2) := by
      apply Subtype.ext; funext x; exact Fin.elim0 (x.cast hbc0)
    change (if noIntraMixed w₁ f ∧ P (castFpf h1 (bRestriction w₁ f hm1)) then
        fpfCrossWeight (nativeQ q) (mixedColor w₁) f else 0) =
      if noIntraMixed w₂ (castFpf hlen_eq f) ∧ P (castFpf h2 (bRestriction w₂ (castFpf hlen_eq f) hm2)) then
        fpfCrossWeight (nativeQ q) (mixedColor w₂) (castFpf hlen_eq f) else 0
    rw [hrest]
    by_cases hP : P (castFpf h2 (bRestriction w₂ (castFpf hlen_eq f) hm2))
    · rw [if_pos ⟨hni1, hP⟩, if_pos ⟨hni2, hP⟩]
      unfold fpfCrossWeight
      have h1' : IsEmpty (Fin (mixedLen w₁)) := by rw [hN0]; infer_instance
      have h2' : IsEmpty (Fin (mixedLen w₂)) := by rw [hN0']; infer_instance
      rw [Fintype.prod_empty, Fintype.prod_empty]
    · rw [if_neg (fun h => hP h.2), if_neg (fun h => hP h.2)]
  · have hNpos : 0 < mixedLen w₁ := Nat.pos_of_ne_zero hN0
    let σ : Fin (mixedLen w₁) ≃ Fin (mixedLen w₂) :=
      (rotPow (mixedLen w₁) hNpos m).trans (finCongr hlen_eq)
    have hσ_val : ∀ x : Fin (mixedLen w₁),
        (σ x).val = if x.val < m then mixedLen ws + x.val else x.val - m := by
      intro x
      change (rotPow (mixedLen w₁) hNpos m x).val = _
      rw [rotPow_val hNpos m (by omega) x]
      have hsub : mixedLen w₁ - m = mixedLen ws := by omega
      rw [hsub]
    have hσs_val : ∀ y : Fin (mixedLen w₂),
        (σ.symm y).val = if y.val < mixedLen ws then y.val + m else y.val - mixedLen ws := by
      intro y
      have h := hσ_val (σ.symm y)
      rw [Equiv.apply_symm_apply] at h
      have hy := y.isLt; have hx := (σ.symm y).isLt
      split_ifs at h ⊢ <;> omega
    have hcol_σ : ∀ x : Fin (mixedLen w₁), mixedColor w₂ (σ x) = mixedColor w₁ x := by
      intro x
      by_cases hxm : x.val < m
      · have h1c : mixedColor w₁ x = 0 := by
          change (if h : x.val < m then (0 : Fin 2) else _) = 0; rw [dif_pos hxm]
        have h2c : mixedColor w₂ (σ x) = 0 := by
          have hge : mixedLen ws ≤ (σ x).val := by rw [hσ_val, if_pos hxm]; omega
          rw [mixedColor_append_right ws [Sum.inl m] (σ x) hge]
          change (if h : (σ x).val - mixedLen ws < m then (0 : Fin 2) else _) = 0
          rw [dif_pos (by rw [hσ_val, if_pos hxm]; omega)]
        rw [h1c, h2c]
      · have h1c : mixedColor w₁ x = mixedColor ws ⟨x.val - m, by have := x.isLt; omega⟩ := by
          change (if h : x.val < m then (0 : Fin 2) else mixedColor ws ⟨x.val - m, _⟩) = _
          rw [dif_neg hxm]
        have hlt : (σ x).val < mixedLen ws := by rw [hσ_val, if_neg hxm]; have := x.isLt; omega
        have h2c : mixedColor w₂ (σ x) = mixedColor ws ⟨(σ x).val, hlt⟩ :=
          mixedColor_append_left ws [Sum.inl m] (σ x) hlt
        rw [h1c, h2c]; congr 1; apply Fin.ext; rw [hσ_val, if_neg hxm]
    have hslot_σ : ∀ x₁ x₂ : Fin (mixedLen w₁),
        mixedSlotOf w₂ (σ x₁).val = mixedSlotOf w₂ (σ x₂).val ↔
        mixedSlotOf w₁ x₁.val = mixedSlotOf w₁ x₂.val := by
      intro x₁ x₂
      have hslot_one : ∀ x : Fin (mixedLen w₁),
          mixedSlotOf w₁ x.val = if x.val < m then 0 else 1 + mixedSlotOf ws (x.val - m) := by
        intro x; rfl
      have hslot_two : ∀ x : Fin (mixedLen w₁),
          mixedSlotOf w₂ (σ x).val = if x.val < m then ws.length else mixedSlotOf ws (x.val - m) := by
        intro x
        by_cases hxm : x.val < m
        · rw [if_pos hxm, hσ_val, if_pos hxm, mixedSlotOf_append_right]
          have : mixedSlotOf [Sum.inl m] x.val = 0 := by simp [mixedSlotOf, hxm]
          rw [this, add_zero]
        · rw [if_neg hxm, hσ_val, if_neg hxm]
          have hlt : x.val - m < mixedLen ws := by have := x.isLt; omega
          exact mixedSlotOf_append_left ws [Sum.inl m] hlt
      rw [hslot_one, hslot_one, hslot_two, hslot_two]
      by_cases hx1 : x₁.val < m <;> by_cases hx2 : x₂.val < m
      · simp [hx1, hx2]
      · have hlt2 : mixedSlotOf ws (x₂.val - m) < ws.length := mixedSlotOf_lt ws (by have := x₂.isLt; omega)
        simp only [hx1, hx2, ↓reduceIte]; constructor <;> intro h <;> omega
      · have hlt1 : mixedSlotOf ws (x₁.val - m) < ws.length := mixedSlotOf_lt ws (by have := x₁.isLt; omega)
        simp only [hx1, hx2, ↓reduceIte]; constructor <;> intro h <;> omega
      · simp only [hx1, hx2, ↓reduceIte]; constructor <;> intro h <;> omega
    -- `bPosEmb` relation: `σ (bPosEmb w₁ s) = bPosEmb w₂ (s.cast (h1.trans h2.symm))`!
    have hbEmb_σ : ∀ s : Fin (bCount w₁),
        σ (bPosEmb w₁ s) = bPosEmb w₂ (s.cast (h1.trans h2.symm)) := by
      have h1w : ∀ s : Fin (bCount w₁), (bPosEmb w₁ s).val = m + (bPosEmb ws (s.cast h1)).val := by
        intro s
        have hval := bPosEmb_append_right [Sum.inl m] ws (s.cast h1)
        have h0 : bCount [Sum.inl m] = 0 := bCount_inl m
        have hlen0 : mixedLen [Sum.inl m] = m := by simp [mixedLen]
        rw [hlen0] at hval
        have harg : (⟨bCount [Sum.inl m] + (s.cast h1).val,
            lt_of_lt_of_eq (Nat.add_lt_add_left (s.cast h1).isLt _) (bCount_append [Sum.inl m] ws).symm⟩ :
            Fin (bCount ([Sum.inl m] ++ ws))) = s := Fin.ext (by simp [h0])
        rw [harg] at hval
        exact hval
      have h2w : ∀ s : Fin (bCount w₂), (bPosEmb w₂ s).val = (bPosEmb ws (s.cast h2)).val := by
        intro s
        have hval := bPosEmb_append_left ws [Sum.inl m] (s.cast h2)
        have harg : (⟨(s.cast h2).val,
            lt_of_lt_of_eq (lt_of_lt_of_le (s.cast h2).isLt (Nat.le_add_right _ _)) (bCount_append ws [Sum.inl m]).symm⟩ :
            Fin (bCount (ws ++ [Sum.inl m]))) = s := Fin.ext rfl
        rw [harg] at hval; exact hval
      intro s
      apply Fin.ext
      rw [hσ_val, h1w s, h2w (s.cast (h1.trans h2.symm))]
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      rfl
    unfold fpfMixedWickSumB
    refine Fintype.sum_equiv (conjFpfEquiv σ) _ _ fun f => ?_
    change (if hf : fpfMatches (mixedColor w₁) f then
        if noIntraMixed w₁ f ∧ P (castFpf h1 (bRestriction w₁ f hf)) then
          fpfCrossWeight (nativeQ q) (mixedColor w₁) f else 0 else 0) =
      if hf : fpfMatches (mixedColor w₂) (conjFpf σ f) then
        if noIntraMixed w₂ (conjFpf σ f) ∧ P (castFpf h2 (bRestriction w₂ (conjFpf σ f) hf)) then
          fpfCrossWeight (nativeQ q) (mixedColor w₂) (conjFpf σ f) else 0 else 0
    have hm_iff : fpfMatches (mixedColor w₁) f ↔ fpfMatches (mixedColor w₂) (conjFpf σ f) := by
      constructor
      · intro hm y
        rw [conjFpf_apply, hcol_σ, hm (σ.symm y), ← hcol_σ, Equiv.apply_symm_apply]
      · intro hm x
        have := hm (σ x)
        rw [conjFpf_apply, Equiv.symm_apply_apply, hcol_σ, hcol_σ] at this
        exact this
    by_cases hf : fpfMatches (mixedColor w₁) f
    · have hf2 : fpfMatches (mixedColor w₂) (conjFpf σ f) := hm_iff.mp hf
      rw [dif_pos hf, dif_pos hf2]
      have hni_iff : noIntraMixed w₁ f ↔ noIntraMixed w₂ (conjFpf σ f) := by
        constructor
        · intro hni y heq
          have := (hslot_σ (f.val (σ.symm y)) (σ.symm y)).mp (by simpa [conjFpf_apply] using heq)
          exact hni (σ.symm y) this
        · intro hni x heq
          have := (hslot_σ (f.val x) x).mpr heq
          exact hni (σ x) (by simpa [conjFpf_apply] using this)
      have hrest : castFpf h1 (bRestriction w₁ f hf) = castFpf h2 (bRestriction w₂ (conjFpf σ f) hf2) := by
        apply Subtype.ext; funext s
        have heq1 := bPosEmb_bRestriction w₁ f hf (s.cast h1.symm)
        have heq2 := bPosEmb_bRestriction w₂ (conjFpf σ f) hf2 (s.cast h2.symm)
        have h3 : bPosEmb w₂ (((bRestriction w₁ f hf).val (s.cast h1.symm)).cast (h1.trans h2.symm)) =
            bPosEmb w₂ ((bRestriction w₂ (conjFpf σ f) hf2).val (s.cast h2.symm)) := by
          rw [← hbEmb_σ, heq1, heq2]
          simp only [conjFpf_apply]
          congr 1
          have := hbEmb_σ (s.cast h1.symm)
          have hcast : (s.cast h1.symm).cast (h1.trans h2.symm) = s.cast h2.symm := by apply Fin.ext; rfl
          rw [hcast] at this
          exact congrArg f.val ((Equiv.symm_apply_eq σ).mpr this.symm).symm
        have hinj := (bPosEmb w₂).injective h3
        exact Fin.ext (by simpa [castFpf_apply] using congrArg Fin.val hinj)
      have hcr : fpfCrossWeight (nativeQ q) (mixedColor w₁) f =
          fpfCrossWeight (nativeQ q) (mixedColor w₂) (conjFpf σ f) := by
        have hrot := fpfCrossWeight_conj_rotPow hNpos (nativeQ q) (nativeQ_symm q) (mixedColor w₁) f hf m
        rw [← hrot]
        symm
        unfold fpfCrossWeight
        refine Fintype.prod_equiv (finCongr hlen_eq.symm) _ _ fun i => ?_
        refine Fintype.prod_equiv (finCongr hlen_eq.symm) _ _ fun j => ?_
        have hcol_eq : ∀ y : Fin (mixedLen w₂),
            mixedColor w₂ y = (mixedColor w₁ ∘ (rotPow (mixedLen w₁) hNpos m).symm) (y.cast hlen_eq.symm) := by
          intro y
          have h := hcol_σ (σ.symm y)
          rw [Equiv.apply_symm_apply] at h
          rw [h]; rfl
        have hval_eq : ∀ y : Fin (mixedLen w₂),
            ((conjFpf σ f).val y).cast hlen_eq.symm =
              (conjFpf (rotPow (mixedLen w₁) hNpos m) f).val (y.cast hlen_eq.symm) := by
          intro y; apply Fin.ext; rfl
        have hlt_iff : (i < j ∧ j < (conjFpf σ f).val i ∧ (conjFpf σ f).val i < (conjFpf σ f).val j) ↔
            (i.cast hlen_eq.symm < j.cast hlen_eq.symm ∧
             j.cast hlen_eq.symm < (conjFpf (rotPow (mixedLen w₁) hNpos m) f).val (i.cast hlen_eq.symm) ∧
             (conjFpf (rotPow (mixedLen w₁) hNpos m) f).val (i.cast hlen_eq.symm) <
               (conjFpf (rotPow (mixedLen w₁) hNpos m) f).val (j.cast hlen_eq.symm)) := by
          rw [← hval_eq i, ← hval_eq j]; simp only [Fin.lt_def, Fin.val_cast]
        rw [hcol_eq i, hcol_eq j]
        exact if_congr hlt_iff rfl rfl
      rw [hrest, hcr]
      by_cases hcond : noIntraMixed w₁ f ∧ P (castFpf h2 (bRestriction w₂ (conjFpf σ f) hf2))
      · rw [if_pos hcond, if_pos ⟨hni_iff.mp hcond.1, hcond.2⟩]
      · rw [if_neg hcond, if_neg (fun h => hcond ⟨hni_iff.mpr h.1, h.2⟩)]
    · rw [dif_neg hf, dif_neg (mt hm_iff.mpr hf)]

/-- `abWord ns` matches `blockColor ns`, `noIntraSlotA ns`, and `hasConnectedBGraph ns` under `pairPartnerEquiv`! -/
theorem fpfMixedWickSumB_abWord_connected_eq_connectedBCoeff (q : ℝ) {r : ℕ} (ns : Fin r → ℕ) :
    fpfMixedWickSumB q (abWord ns) (fun h => fpfConnected (castFpf (bCount_abWord ns) h)) =
      connectedBCoeff q ns := by
  classical
  have hlen : mixedLen (abWord ns) = blockWordLen ns := mixedLen_abWord ns
  -- Helper: compute `mixedColor (abWord ns)` and `mixedSlotOf (abWord ns)` explicitly!
  have hab_prefix : ∀ {m : ℕ} (ms : Fin m → ℕ) (i : Fin m),
      (∑ t : Fin m, if t.val < i.val then (ms t + 1) else 0) =
        mixedLen ((List.ofFn fun t : Fin i.val => [Sum.inl (ms ⟨t.val, lt_trans t.isLt i.isLt⟩), Sum.inr ()]).flatten) := by
    intro m ms i
    induction m with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [mixedLen]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
        rw [List.ofFn_succ, List.flatten_cons, mixedLen_append]
        have hhead : mixedLen [Sum.inl (ms 0), Sum.inr ()] = ms 0 + 1 := by simp [mixedLen]
        have h0eq : (⟨(0 : Fin (j.val + 1)).val, lt_trans (0 : Fin (j.val + 1)).isLt j.succ.isLt⟩ : Fin (k + 1)) = 0 :=
          Fin.ext rfl
        rw [h0eq, hhead, ih (fun t => ms t.succ) j]
        rfl
  -- Direct characterization of `bSlotPos ns s` inside `abWord ns`
  have hbPos_val : ∀ s : Fin r, (bPosEmb (abWord ns) (s.cast (bCount_abWord ns).symm)).val = (bSlotPos ns s).val := by
    have hemb : ∀ s : Fin r, (bSlotPos ns s).val < mixedLen (abWord ns) ∧
        mixedColor (abWord ns) ⟨(bSlotPos ns s).val, by rw [hlen]; exact (bSlotPos ns s).isLt⟩ = 1 := by
      intro s
      refine ⟨by rw [hlen]; exact (bSlotPos ns s).isLt, ?_⟩
      -- Split `abWord ns = prefix ++ [Sum.inl (ns s), Sum.inr ()] ++ suffix`
      have hsplit : abWord ns =
          ((List.ofFn fun t : Fin s.val => [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten ++
            [Sum.inl (ns s), Sum.inr ()]) ++
          (List.ofFn fun t : Fin (r - 1 - s.val) =>
            [Sum.inl (ns ⟨s.val + 1 + t.val, by omega⟩), Sum.inr ()]).flatten := by
        unfold abWord
        have hsing : ([Sum.inl (ns s), Sum.inr ()] : List (ℕ ⊕ Unit)) = ([[Sum.inl (ns s), Sum.inr ()]] : List (List (ℕ ⊕ Unit))).flatten := by simp
        conv_rhs => rw [hsing, ← List.flatten_append, ← List.flatten_append]
        congr 1
        refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
          List.length_singleton]
        split_ifs with h1 h2
        · simp
        · have heq : idx = s.val := by omega
          simp only [List.getElem_singleton]
          congr 2; congr 1; apply Fin.ext; exact heq
        · congr 2; congr 1; apply Fin.ext; dsimp only; omega
      have hpre_len : mixedLen ((List.ofFn fun t : Fin s.val =>
            [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten) =
          ∑ t : Fin r, if t.val < s.val then (ns t + 1) else 0 := (hab_prefix ns s).symm
      have hb_val : (bSlotPos ns s).val =
          (∑ t : Fin r, if t.val < s.val then (ns t + 1) else 0) + ns s := by
        unfold bSlotPos blockSlotOffset
        simp only [Finset.sum_filter, Fin.lt_def]
      have hlt_mid : (bSlotPos ns s).val <
          mixedLen ((List.ofFn fun t : Fin s.val =>
            [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten ++ [Sum.inl (ns s), Sum.inr ()]) := by
        rw [mixedLen_append, hpre_len, hb_val]; simp [mixedLen]
      have hge_pre : mixedLen ((List.ofFn fun t : Fin s.val =>
            [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten) ≤ (bSlotPos ns s).val := by
        rw [hpre_len, hb_val]; omega
      have hcol_rew : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂) (j : Fin (mixedLen w₁)),
          mixedColor w₁ j = mixedColor w₂ (j.cast (by rw [hw])) := by
        intro _ _ hw _; subst hw; rfl
      rw [hcol_rew hsplit, mixedColor_append_left _ _ _ hlt_mid, mixedColor_append_right _ _ _ hge_pre]
      change (if h : (bSlotPos ns s).val - _ < ns s then (0 : Fin 2) else
        if h2 : (bSlotPos ns s).val - _ - ns s < 1 then (1 : Fin 2) else _) = 1
      rw [dif_neg (by rw [hpre_len, hb_val]; omega), dif_pos (by rw [hpre_len, hb_val]; omega)]
    -- Use `Finset.orderEmbOfFin_unique` on `bPosSet (abWord ns)`!
    let emb : Fin r ↪o Fin (mixedLen (abWord ns)) :=
      OrderEmbedding.ofStrictMono (fun s => (bSlotPos ns s).cast hlen.symm)
        (fun a b hab => by
          change (bSlotPos ns a).val < (bSlotPos ns b).val
          exact bSlotPos_strictMono ns hab)
    have hrange : Set.range emb = (bPosSet (abWord ns) : Set (Fin (mixedLen (abWord ns)))) := by
      have hsub : Set.range emb ⊆ (bPosSet (abWord ns) : Set (Fin (mixedLen (abWord ns)))) := by
        rintro _ ⟨s, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hemb s).2⟩)
      have hcard : (Finset.univ.image emb).card = (bPosSet (abWord ns)).card := by
        rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
        exact (bCount_abWord ns).symm
      have heq_fs := Finset.eq_of_subset_of_card_le (by
        intro x hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact hsub ⟨s, rfl⟩) hcard.ge
      ext x; rw [← heq_fs, Finset.mem_coe, Finset.mem_image]; simp
    have huniq := Finset.orderEmbOfFin_unique (s := bPosSet (abWord ns)) (h := bCount_abWord ns)
      (f := emb) (fun s => by rw [← Finset.mem_coe, ← hrange]; exact ⟨s, rfl⟩) emb.strictMono
    intro s
    have h := congrArg (fun f : Fin r → Fin (mixedLen (abWord ns)) => (f s).val) huniq
    simpa [bPosEmb, emb] using h.symm
  have hcol_eq : ∀ j : Fin (mixedLen (abWord ns)),
      mixedColor (abWord ns) j = blockColor ns (j.cast hlen) := by
    intro j
    unfold blockColor
    by_cases h1 : mixedColor (abWord ns) j = 1
    · rw [h1]
      have hj_mem : j ∈ (bPosSet (abWord ns) : Set (Fin (mixedLen (abWord ns)))) :=
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hj_range : j ∈ Set.range ((bPosSet (abWord ns)).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hj_mem
      obtain ⟨s, hs⟩ := hj_range
      have hex : ∃ t : Fin r, bSlotPos ns t = j.cast hlen :=
        ⟨s.cast (bCount_abWord ns), Fin.ext (by
          rw [← hbPos_val]; simpa [bPosEmb] using congrArg Fin.val hs)⟩
      rw [if_pos hex]
    · have hj0 : mixedColor (abWord ns) j = 0 := by
        apply Fin.ext
        have hlt2 := (mixedColor (abWord ns) j).isLt
        have hne1 : (mixedColor (abWord ns) j).val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      rw [hj0, if_neg]
      rintro ⟨t, ht⟩
      have hjt : j = bPosEmb (abWord ns) (t.cast (bCount_abWord ns).symm) :=
        Fin.ext (by rw [hbPos_val]; exact (congrArg Fin.val ht).symm)
      have h1' : mixedColor (abWord ns) j = 1 := by
        rw [hjt]; exact bPosEmb_color (abWord ns) _
      rw [hj0] at h1'; exact absurd h1' (by decide)
  -- Check `mixedSlotOf (abWord ns)` vs `blockSlotOf ns` on `A`-positions (`color = 0`)
  have hslot_eq : ∀ j : Fin (mixedLen (abWord ns)),
      mixedColor (abWord ns) j = 0 →
        mixedSlotOf (abWord ns) j.val = 2 * (blockSlotOf ns (j.cast hlen)).val := by
    intro j hj0
    -- By induction on `r`!
    have hgen : ∀ {m : ℕ} (ms : Fin m → ℕ) (x : Fin (mixedLen (abWord ms))),
        mixedColor (abWord ms) x = 0 →
        mixedSlotOf (abWord ms) x.val = 2 * (blockSlotOf ms (x.cast (mixedLen_abWord ms))).val := by
      intro m
      induction m with
      | zero => intro ms x; exact Fin.elim0 (x.cast (by simp [abWord, mixedLen]))
      | succ k ih =>
        intro ms x hx0
        have hab_s : abWord ms = [Sum.inl (ms 0), Sum.inr ()] ++ abWord (fun i => ms i.succ) := by
          unfold abWord; rw [List.ofFn_succ, List.flatten_cons]
        have hlen_head : mixedLen [Sum.inl (ms 0), Sum.inr ()] = ms 0 + 1 := by simp [mixedLen]
        have hlen_m : mixedLen (abWord ms) = (ms 0 + 1) + mixedLen (abWord (fun i => ms i.succ)) := by
          rw [hab_s, mixedLen_append, hlen_head]
        have hslot_uniq : ∀ {m : ℕ} (qs : Fin m → ℕ) (z : Fin (blockWordLen qs)) (s : Fin m),
            blockSlotOffset qs s ≤ z.val → z.val ≤ (bSlotPos qs s).val → blockSlotOf qs z = s := by
          intro m qs z s h1 h2
          rcases lt_trichotomy (blockSlotOf qs z) s with hlt | heq | hgt
          · exfalso
            have hle1 := val_le_bSlotPos_blockSlotOf qs z
            have hlt2 := blockSlotOffset_add_le_next qs hlt
            unfold bSlotPos at hle1; dsimp only at hle1; omega
          · exact heq
          · exfalso
            have hle1 := blockSlotOffset_le_of_blockSlotOf qs z
            have hlt2 := blockSlotOffset_add_le_next qs hgt
            unfold bSlotPos at h2; dsimp only at h2; omega
        by_cases hlt : x.val < ms 0
        · have hsL : mixedSlotOf (abWord ms) x.val = 0 := by
            have hrew : ∀ (v : ℕ), mixedSlotOf (abWord ms) v =
                mixedSlotOf ([Sum.inl (ms 0), Sum.inr ()] ++ abWord (fun i => ms i.succ)) v :=
              fun _ => congrFun (congrArg mixedSlotOf hab_s) _
            rw [hrew, mixedSlotOf_append_left _ _ (by rw [hlen_head]; omega)]
            simp [mixedSlotOf, hlt]
          have hsR : (blockSlotOf ms (x.cast (mixedLen_abWord ms))).val = 0 := by
            have h0 : blockSlotOf ms (x.cast (mixedLen_abWord ms)) = 0 := by
              refine hslot_uniq ms _ 0 ?_ ?_
              · unfold blockSlotOffset
                rw [Finset.sum_eq_zero (fun i hi => absurd (Finset.mem_filter.mp hi).2 (by simp [Fin.lt_def]))]
                exact Nat.zero_le _
              · show (x.cast (mixedLen_abWord ms)).val ≤ blockSlotOffset ms 0 + ms 0
                unfold blockSlotOffset
                rw [Finset.sum_eq_zero (fun i hi => absurd (Finset.mem_filter.mp hi).2 (by simp [Fin.lt_def]))]
                simp only [Fin.val_cast]; omega
            simp [h0]
          rw [hsL, hsR]
        · by_cases heq : x.val = ms 0
          · -- Contradiction: position `ms 0` has color `1`!
            have h1 : mixedColor (abWord ms) x = 1 := by
              have hrew : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂) (y : Fin (mixedLen w₁)),
                  mixedColor w₁ y = mixedColor w₂ (y.cast (by rw [hw])) := fun hw _ => by subst hw; rfl
              rw [hrew hab_s, mixedColor_append_left _ _ _ (by simp only [Fin.val_cast, hlen_head]; omega)]
              change (if h : x.val < ms 0 then (0 : Fin 2) else if h2 : x.val - ms 0 < 1 then (1 : Fin 2) else _) = 1
              rw [dif_neg hlt, dif_pos (by omega)]
            rw [hx0] at h1; exact absurd h1 (by decide)
          · have hgt : ms 0 + 1 ≤ x.val := by omega
            let x' : Fin (mixedLen (abWord (fun i => ms i.succ))) := ⟨x.val - (ms 0 + 1), by omega⟩
            have hx'0 : mixedColor (abWord (fun i => ms i.succ)) x' = 0 := by
              have hrew : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂) (y : Fin (mixedLen w₁)),
                  mixedColor w₁ y = mixedColor w₂ (y.cast (by rw [hw])) := fun hw _ => by subst hw; rfl
              have h := hrew hab_s x
              rw [mixedColor_append_right _ _ _ (by simp only [Fin.val_cast, hlen_head]; exact hgt)] at h
              rw [← hx0, h]
              exact congrArg (mixedColor (abWord fun i => ms i.succ)) (Fin.ext (by simp [x', hlen_head]))
            have hsL : mixedSlotOf (abWord ms) x.val = 2 + mixedSlotOf (abWord (fun i => ms i.succ)) x'.val := by
              have hrew : ∀ (v : ℕ), mixedSlotOf (abWord ms) v =
                  mixedSlotOf ([Sum.inl (ms 0), Sum.inr ()] ++ abWord (fun i => ms i.succ)) v :=
                fun _ => congrFun (congrArg mixedSlotOf hab_s) _
              rw [hrew]
              have hsplit : x.val = mixedLen [Sum.inl (ms 0), Sum.inr ()] + x'.val := by simp [x', hlen_head]; omega
              rw [hsplit, mixedSlotOf_append_right]; rfl
            have hsR : (blockSlotOf ms (x.cast (mixedLen_abWord ms))).val =
                1 + (blockSlotOf (fun i => ms i.succ) (x'.cast (mixedLen_abWord _))).val := by
              set s' : Fin k := blockSlotOf (fun i => ms i.succ) (x'.cast (mixedLen_abWord _)) with hs'_def
              have hoff_succ : blockSlotOffset ms s'.succ = (ms 0 + 1) + blockSlotOffset (fun i => ms i.succ) s' := by
                unfold blockSlotOffset
                simp only [Finset.sum_filter, Fin.lt_def, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
                  Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
              have h1 : blockSlotOffset ms s'.succ ≤ (x.cast (mixedLen_abWord ms)).val := by
                have := blockSlotOffset_le_of_blockSlotOf (fun i => ms i.succ) (x'.cast (mixedLen_abWord _))
                rw [← hs'_def] at this
                simp only [Fin.val_cast, x'] at this ⊢; rw [hoff_succ]; omega
              have h2 : (x.cast (mixedLen_abWord ms)).val ≤ (bSlotPos ms s'.succ).val := by
                have := val_le_bSlotPos_blockSlotOf (fun i => ms i.succ) (x'.cast (mixedLen_abWord _))
                rw [← hs'_def] at this
                change (x'.cast (mixedLen_abWord _)).val ≤ blockSlotOffset (fun i => ms i.succ) s' + ms s'.succ at this
                change (x.cast (mixedLen_abWord ms)).val ≤ blockSlotOffset ms s'.succ + ms s'.succ
                simp only [Fin.val_cast, x'] at this ⊢; rw [hoff_succ]; omega
              have heq_s := hslot_uniq ms (x.cast (mixedLen_abWord ms)) s'.succ h1 h2
              rw [heq_s, Fin.val_succ]; omega
            rw [hsL, hsR, ih (fun i => ms i.succ) x' hx'0]; omega
    exact hgen ns j hj0
  -- Now compare the two sums directly via `pairPartnerEquiv`!
  unfold connectedBCoeff
  have hsum_eq :
      ((replicaPairings (List.finRange (blockWordLen ns))).attach.map fun p =>
        if synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p then
          blockPairingWeight q ns p
        else 0).sum =
      ∑ f : FpfInvolution (blockWordLen ns),
        let p := (pairPartnerEquiv (blockWordLen ns)).symm f
        if synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p then
          blockPairingWeight q ns p
        else 0 := by
    have h1 := replicaPairings_sum_eq_fpfSum (N := blockWordLen ns) (fun f =>
      let p := (pairPartnerEquiv (blockWordLen ns)).symm f
      if synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p then
        blockPairingWeight q ns p
      else 0)
    rw [← h1]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Equiv.symm_apply_apply]
  rw [hsum_eq]
  unfold fpfMixedWickSumB
  refine Fintype.sum_equiv (castFpf hlen) _ _ fun f => ?_
  let f' := castFpf hlen f
  let p := (pairPartnerEquiv (blockWordLen ns)).symm f'
  have hp_f' : pairPartnerEquiv (blockWordLen ns) p = f' := (pairPartnerEquiv _).apply_symm_apply f'
  have hp_partner : ∀ j, pairPartner p j = f'.val j := fun j => by
    simpa [pairPartnerEquiv_apply] using congrFun (congrArg Subtype.val hp_f') j
  have hmatch_iff : fpfMatches (mixedColor (abWord ns)) f ↔ synchronizedPairMatches p (blockColor ns) := by
    rw [synchronizedPairMatches_iff_fpfMatches, hp_f']
    constructor
    · intro hm j
      have := hm (j.cast hlen.symm)
      rw [hcol_eq, hcol_eq] at this
      simpa [f', castFpf_apply, Fin.cast_cast, Fin.cast_refl] using this
    · intro hm j
      have := hm (j.cast hlen)
      rw [hcol_eq, hcol_eq]
      simpa [f', castFpf_apply, Fin.cast_cast, Fin.cast_refl] using this
  by_cases hf : fpfMatches (mixedColor (abWord ns)) f
  · have hpm : synchronizedPairMatches p (blockColor ns) := hmatch_iff.mp hf
    rw [dif_pos hf]
    have hni_iff : noIntraMixed (abWord ns) f ↔ noIntraSlotA ns p := by
      constructor
      · intro hni e he hce
        obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner p e.1 e.2).mp he
        rw [hp_partner] at hpar
        have h1 : mixedColor (abWord ns) (e.1.cast hlen.symm) = 0 := by
          rw [hcol_eq]; simpa [Fin.cast_cast, Fin.cast_refl] using hce
        have h2 : mixedColor (abWord ns) (e.2.cast hlen.symm) = 0 := by
          rw [hcol_eq]; simpa [Fin.cast_cast, Fin.cast_refl, ← hpar, ← hp_partner,
            pairPartner_matches p (blockColor ns) hpm] using hce
        have hne := hni (e.1.cast hlen.symm)
        have hfe1 : f.val (e.1.cast hlen.symm) = e.2.cast hlen.symm := by
          apply Fin.ext; simpa [f', castFpf_apply] using congrArg Fin.val hpar
        rw [hfe1, hslot_eq _ h2, hslot_eq _ h1] at hne
        intro heq; apply hne; simp [heq]
      · intro hno j heq
        by_cases hj0 : mixedColor (abWord ns) j = 0
        · have hfj0 : mixedColor (abWord ns) (f.val j) = 0 := by rw [hf j, hj0]
          rw [hslot_eq _ hfj0, hslot_eq _ hj0] at heq
          have hslot_eq' : blockSlotOf ns ((f.val j).cast hlen) = blockSlotOf ns (j.cast hlen) :=
            Fin.ext (by omega)
          have hj_ne : j.cast hlen ≠ (f.val j).cast hlen := fun h =>
            f.property.2 j (Fin.ext (by simpa using (congrArg Fin.val h).symm))
          have hpar1 : pairPartner p (j.cast hlen) = (f.val j).cast hlen := by
            rw [hp_partner]; apply Fin.ext; simp [f', castFpf_apply]
          have hce : blockColor ns (j.cast hlen) = 0 := by rw [← hcol_eq]; exact hj0
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · exact hno _ ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hlt, hpar1⟩) hce hslot_eq'.symm
          · have hpar2 : pairPartner p ((f.val j).cast hlen) = j.cast hlen := by
              rw [← hpar1, pairPartner_involutive]
            have hce2 : blockColor ns ((f.val j).cast hlen) = 0 := by rw [← hcol_eq]; exact hfj0
            exact hno _ ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hgt, hpar2⟩) hce2 hslot_eq'
        · -- `j` has color 1 (`B`), so `f.val j ≠ j` and distinct `B`-positions have distinct slots!
          have hj1 : mixedColor (abWord ns) j = 1 := by
            apply Fin.ext
            have hlt2 := (mixedColor (abWord ns) j).isLt
            have hne0 : (mixedColor (abWord ns) j).val ≠ 0 := fun h => hj0 (Fin.ext h)
            omega
          have hfj1 : mixedColor (abWord ns) (f.val j) = 1 := by rw [hf j, hj1]
          have hslot_b : ∀ x : Fin (mixedLen (abWord ns)), mixedColor (abWord ns) x = 1 →
              ∃ s : Fin r, x = bPosEmb (abWord ns) (s.cast (bCount_abWord ns).symm) ∧
                mixedSlotOf (abWord ns) x.val = 2 * s.val + 1 := by
            intro x hx1
            have hx_mem : x ∈ (bPosSet (abWord ns) : Set (Fin (mixedLen (abWord ns)))) :=
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
            have hx_range : x ∈ Set.range ((bPosSet (abWord ns)).orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hx_mem
            obtain ⟨s', hs'⟩ := hx_range
            let s : Fin r := s'.cast (bCount_abWord ns)
            refine ⟨s, Fin.ext (by simpa [bPosEmb, s] using (congrArg Fin.val hs').symm), ?_⟩
            -- Compute `mixedSlotOf (abWord ns) (bSlotPos ns s).val = 2 * s.val + 1`
            have hxv : x.val = (bSlotPos ns s).val := by
              rw [← hbPos_val]; simpa [bPosEmb, s] using (congrArg Fin.val hs').symm
            rw [hxv]
            have hsplit : abWord ns =
                ((List.ofFn fun t : Fin s.val => [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten ++
                  [Sum.inl (ns s), Sum.inr ()]) ++
                (List.ofFn fun t : Fin (r - 1 - s.val) =>
                  [Sum.inl (ns ⟨s.val + 1 + t.val, by omega⟩), Sum.inr ()]).flatten := by
              unfold abWord
              have hsing : ([Sum.inl (ns s), Sum.inr ()] : List (ℕ ⊕ Unit)) =
                  ([[Sum.inl (ns s), Sum.inr ()]] : List (List (ℕ ⊕ Unit))).flatten := by simp
              conv_rhs => rw [hsing, ← List.flatten_append, ← List.flatten_append]
              congr 1
              refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
              simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
                List.length_singleton]
              split_ifs with h1 h2
              · simp
              · have heq' : idx = s.val := by omega
                simp only [List.getElem_singleton]
                congr 2; congr 1; apply Fin.ext; exact heq'
              · congr 2; congr 1; apply Fin.ext; dsimp only; omega
            have hpre_len : mixedLen ((List.ofFn fun t : Fin s.val =>
                  [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten) =
                ∑ t : Fin r, if t.val < s.val then (ns t + 1) else 0 := (hab_prefix ns s).symm
            have hpre_list_len : ((List.ofFn fun t : Fin s.val =>
                  [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten).length = 2 * s.val := by
              rw [List.length_flatten, List.map_ofFn]
              have : (List.ofFn fun _ : Fin s.val => 2) = List.replicate s.val 2 := by
                refine List.ext_getElem (by simp) fun _ _ _ => by simp
              change (List.ofFn fun _ : Fin s.val => 2).sum = 2 * s.val
              rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
            have hb_val : (bSlotPos ns s).val =
                mixedLen ((List.ofFn fun t : Fin s.val =>
                  [Sum.inl (ns ⟨t.val, lt_trans t.isLt s.isLt⟩), Sum.inr ()]).flatten) + ns s := by
              rw [hpre_len]; unfold bSlotPos blockSlotOffset; simp only [Finset.sum_filter, Fin.lt_def]
            rw [hsplit, mixedSlotOf_append_left _ _ (by rw [mixedLen_append, hb_val]; simp [mixedLen]),
              hb_val, mixedSlotOf_append_right, hpre_list_len]
            simp [mixedSlotOf]
          obtain ⟨s₁, hs₁, hms₁⟩ := hslot_b j hj1
          obtain ⟨s₂, hs₂, hms₂⟩ := hslot_b (f.val j) hfj1
          rw [hms₁, hms₂] at heq
          have hss : s₂ = s₁ := Fin.ext (by omega)
          rw [← hss] at hs₁
          exact f.property.2 j (hs₂.trans hs₁.symm)
    -- Next: `fpfConnected (castFpf (bCount_abWord ns) (bRestriction (abWord ns) f hf)) ↔ hasConnectedBGraph ns p`!
    have hconn_iff : fpfConnected (castFpf (bCount_abWord ns) (bRestriction (abWord ns) f hf)) ↔
        hasConnectedBGraph ns p := by
      let gB : FpfInvolution r := castFpf (bCount_abWord ns) (bRestriction (abWord ns) f hf)
      have hgB_partner : ∀ s : Fin r, bSlotPos ns (gB.val s) = pairPartner p (bSlotPos ns s) := by
        intro s
        have h1 := bPosEmb_bRestriction (abWord ns) f hf (s.cast (bCount_abWord ns).symm)
        have h2 := congrArg Fin.val h1
        have h3 : (bPosEmb (abWord ns) ((bRestriction (abWord ns) f hf).val (s.cast (bCount_abWord ns).symm))).val =
            (bSlotPos ns (gB.val s)).val := by
          have := hbPos_val (gB.val s)
          rw [← this]; congr 2; apply Fin.ext; simp [gB, castFpf_apply]
        have h4 : (f.val (bPosEmb (abWord ns) (s.cast (bCount_abWord ns).symm))).val =
            (pairPartner p (bSlotPos ns s)).val := by
          rw [hp_partner]; simp only [f', castFpf_apply, Fin.val_cast]
          exact congrArg Fin.val (congrArg f.val (Fin.ext (hbPos_val s)))
        exact Fin.ext (h3.symm.trans (h2.trans h4))
      let SB : Finset (Fin (blockWordLen ns) × Fin (blockWordLen ns)) :=
        p.val.toFinset.filter fun e => blockColor ns e.1 = 1
      have hSB_mem : ∀ s : Fin r, s < gB.val s → (bSlotPos ns s, bSlotPos ns (gB.val s)) ∈ SB := by
        intro s hlt
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_pairing_iff_pairPartner p _ _).mpr
          ⟨bSlotPos_strictMono ns hlt, (hgB_partner s).symm⟩), ?_⟩
        unfold blockColor; rw [if_pos ⟨s, rfl⟩]
      have hSB_of_mem : ∀ e ∈ SB, ∃ s : Fin r, s < gB.val s ∧ e = (bSlotPos ns s, bSlotPos ns (gB.val s)) := by
        intro e he
        obtain ⟨he_p, he1⟩ := Finset.mem_filter.mp he
        obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner p e.1 e.2).mp (List.mem_toFinset.mp he_p)
        have hs : ∃ s : Fin r, bSlotPos ns s = e.1 := by
          unfold blockColor at he1; by_contra hno; rw [if_neg hno] at he1; exact absurd he1 (by decide)
        obtain ⟨s, hs_eq⟩ := hs
        have h2 : bSlotPos ns (gB.val s) = e.2 := by rw [hgB_partner s, hs_eq, hpar]
        refine ⟨s, (bSlotPos_strictMono ns).lt_iff_lt.mp (by rw [hs_eq, h2]; exact hlt),
          Prod.ext hs_eq.symm h2.symm⟩
      -- Chord map `φ : Fin r → SB` sending `s ↦ (bSlotPos (min s (gB s)), bSlotPos (max s (gB s)))`
      let φ (s : Fin r) : Fin (blockWordLen ns) × Fin (blockWordLen ns) :=
        (bSlotPos ns (min s (gB.val s)), bSlotPos ns (max s (gB.val s)))
      have hφ_mem : ∀ s : Fin r, φ s ∈ SB := by
        intro s
        rcases lt_or_gt_of_ne (gB.property.2 s).symm with hlt | hgt
        · simp only [φ, min_eq_left hlt.le, max_eq_right hlt.le]; exact hSB_mem s hlt
        · have heq : gB.val (gB.val s) = s := gB.property.1 s
          simp only [φ, min_eq_right hgt.le, max_eq_left hgt.le]
          simpa [heq] using hSB_mem (gB.val s) (by rw [heq]; exact hgt)
      have hφ_cross : ∀ u v : Fin r, bChordCrosses (φ u) (φ v) ↔ fpfChordsCross gB u v := by
        intro u v
        unfold bChordCrosses replicaOrientedCrossing fpfChordsCross
        simp only [φ, (bSlotPos_strictMono ns).lt_iff_lt]
      constructor
      · intro hfc
        refine ⟨?_, ?_⟩
        · exact ⟨φ ⟨0, hfc.1⟩, hφ_mem ⟨0, hfc.1⟩⟩
        · intro e₁ he₁ e₂ he₂
          obtain ⟨s₁, hlt₁, rfl⟩ := hSB_of_mem e₁ he₁
          obtain ⟨s₂, hlt₂, rfl⟩ := hSB_of_mem e₂ he₂
          have hφ1 : φ s₁ = (bSlotPos ns s₁, bSlotPos ns (gB.val s₁)) := by
            simp [φ, min_eq_left hlt₁.le, max_eq_right hlt₁.le]
          have hφ2 : φ s₂ = (bSlotPos ns s₂, bSlotPos ns (gB.val s₂)) := by
            simp [φ, min_eq_left hlt₂.le, max_eq_right hlt₂.le]
          rw [← hφ1, ← hφ2]
          have hreach := hfc.2 s₁ s₂
          clear hlt₁ hlt₂ hφ1 hφ2 he₁ he₂
          induction hreach with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hstep ih =>
            rcases hstep with rfl | hcr
            · have hsame : φ (gB.val a) = φ a := by
                simp only [φ, gB.property.1, min_comm, max_comm]
              rwa [hsame]
            · exact Relation.ReflTransGen.tail ih ⟨hφ_mem a, hφ_mem b, (hφ_cross a b).mpr hcr⟩
      · intro hcb
        refine ⟨?_, ?_⟩
        · obtain ⟨e, he⟩ := hcb.1; obtain ⟨s, _, _⟩ := hSB_of_mem e he; exact Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
        · intro u v
          have hreach := hcb.2 (φ u) (hφ_mem u) (φ v) (hφ_mem v)
          -- Show `∀ e ∈ SB, ∀ s : Fin r, φ s = e → fpfReach gB u s` by induction on `hreach`!
          have hgen : ∀ e : Fin (blockWordLen ns) × Fin (blockWordLen ns),
              Relation.ReflTransGen (fun x y => x ∈ SB ∧ y ∈ SB ∧ bChordCrosses x y) (φ u) e →
              ∀ s : Fin r, φ s = e → fpfReach gB u s := by
            intro e hr'
            induction hr' with
            | refl =>
              intro s hs
              -- `φ s = φ u` implies `s = u` or `s = gB u`!
              have h1 := (bSlotPos_strictMono ns).injective (congrArg Prod.fst hs)
              have h2 := (bSlotPos_strictMono ns).injective (congrArg Prod.snd hs)
              have hsu : s = u ∨ s = gB.val u := by
                rcases le_total s (gB.val s) with hs1 | hs1 <;> rcases le_total u (gB.val u) with hu1 | hu1
                · rw [min_eq_left hs1, min_eq_left hu1] at h1; exact Or.inl h1
                · rw [min_eq_left hs1, min_eq_right hu1] at h1; exact Or.inr h1
                · rw [max_eq_left hs1, max_eq_right hu1] at h2; exact Or.inr h2
                · rw [max_eq_left hs1, max_eq_left hu1] at h2; exact Or.inl h2
              rcases hsu with rfl | rfl
              · exact Relation.ReflTransGen.refl
              · exact Relation.ReflTransGen.single (Or.inl rfl)
            | @tail a b _ hstep ih =>
              intro s hs
              obtain ⟨ha, _, hcr⟩ := hstep
              obtain ⟨sa, hlta, rfl⟩ := hSB_of_mem a ha
              have hφa : φ sa = (bSlotPos ns sa, bSlotPos ns (gB.val sa)) := by
                simp [φ, min_eq_left hlta.le, max_eq_right hlta.le]
              have hu_sa : fpfReach gB u sa := ih sa hφa
              have hcr' : fpfChordsCross gB sa s := (hφ_cross sa s).mp (by rw [hφa, hs]; exact hcr)
              exact Relation.ReflTransGen.tail hu_sa (Or.inr hcr')
          exact hgen (φ v) hreach v rfl
    -- Finally: `fpfCrossWeight (nativeQ q) (mixedColor (abWord ns)) f = blockPairingWeight q ns p`!
    have hwt_eq : fpfCrossWeight (nativeQ q) (mixedColor (abWord ns)) f = blockPairingWeight q ns p := by
      unfold blockPairingWeight
      rw [pairing_crossProd_eq_fpfCrossWeight (nativeQ q) (blockColor ns) p, hp_f']
      unfold fpfCrossWeight
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
      simp only [finCongr_apply, f', castFpf_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
        Fin.cast_lt_cast, hcol_eq]
    rw [hwt_eq]
    by_cases hcond : noIntraMixed (abWord ns) f ∧ fpfConnected (castFpf (bCount_abWord ns) (bRestriction (abWord ns) f hf))
    · rw [if_pos hcond, if_pos ⟨hpm, hni_iff.mp hcond.1, hconn_iff.mp hcond.2⟩]
    · rw [if_neg hcond, if_neg (fun h => hcond ⟨hni_iff.mpr h.2.1, hconn_iff.mpr h.2.2⟩)]
  · rw [dif_neg hf, if_neg (fun h => hf (hmatch_iff.mpr h.1))]

/-- Exact identity `fpfMixedWickSumB q (baWord ms) fpfConnected = connectedBCoeff q (ms ∘ finCycPrev)`
for every `r ≥ 1` and `ms : Fin r → ℕ`! -/
theorem fpfMixedWickSumB_baWord_connected_eq_connectedBCoeff (q : ℝ) {r : ℕ} (hr : 0 < r)
    (ms : Fin r → ℕ) :
    fpfMixedWickSumB q (baWord ms) (fun h => fpfConnected (castFpf (bCount_baWord ms) h)) =
      connectedBCoeff q (ms ∘ finCycPrev) := by
  classical
  -- Write `baWord ms = wsMid ++ [Sum.inl mLast]` and `abWord (ms ∘ finCycPrev) = Sum.inl mLast :: wsMid`!
  let mLast : ℕ := ms ⟨r - 1, by omega⟩
  let wsMid : List (ℕ ⊕ Unit) :=
    Sum.inr () :: (List.ofFn fun i : Fin (r - 1) =>
      [Sum.inl (ms ⟨i.val, by omega⟩), Sum.inr ()]).flatten
  have hba_eq : baWord ms = wsMid ++ [Sum.inl mLast] := by
    have hgen : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ),
        baWord f = (Sum.inr () :: (List.ofFn fun i : Fin k =>
          [Sum.inl (f ⟨i.val, by omega⟩), Sum.inr ()]).flatten) ++ [Sum.inl (f ⟨k, Nat.lt_succ_self k⟩)] := by
      intro k
      induction k with
      | zero => intro f; simp [baWord]
      | succ j ih =>
        intro f
        unfold baWord
        rw [List.ofFn_succ, List.flatten_cons]
        have hrest := ih (fun i => f i.succ)
        unfold baWord at hrest
        rw [hrest]
        rw [List.ofFn_succ, List.flatten_cons]
        simp only [List.cons_append, List.nil_append, Fin.val_zero, Fin.val_succ]
        rfl
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr) with ⟨k, rfl⟩
    exact hgen k ms
  have hab_eq : abWord (ms ∘ finCycPrev) = Sum.inl mLast :: wsMid := by
    have h0 : (ms ∘ finCycPrev) ⟨0, hr⟩ = mLast := by
      simp only [Function.comp_apply, mLast, finCycPrev, ↓reduceIte]
    have hsucc : ∀ i : Fin (r - 1),
        (ms ∘ finCycPrev) ⟨i.val + 1, by omega⟩ = ms ⟨i.val, by omega⟩ := by
      intro i
      simp only [Function.comp_apply, finCycPrev, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr) with ⟨k, rfl⟩
    unfold abWord
    rw [List.ofFn_succ, List.flatten_cons]
    have h0' : (ms ∘ finCycPrev) 0 = mLast := h0
    rw [h0']
    dsimp only [wsMid]
    simp only [List.cons_append, List.nil_append]
    congr 2
  have hbc_mid : bCount wsMid = r := by
    have h := bCount_baWord ms
    rw [hba_eq, bCount_append, bCount_inl, add_zero] at h; exact h
  have hbc_app : bCount (wsMid ++ [Sum.inl mLast]) = bCount wsMid := by
    rw [bCount_append, bCount_inl, add_zero]
  have hbc_cons : bCount (Sum.inl mLast :: wsMid) = bCount wsMid := by
    have hs : Sum.inl mLast :: wsMid = [Sum.inl mLast] ++ wsMid := rfl
    rw [hs, bCount_append, bCount_inl, zero_add]
  have hshift := fpfMixedWickSumB_inl_append_eq_append_inl q mLast wsMid
    (fun h => fpfConnected (castFpf hbc_mid h))
  have haux : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂)
      (P₁ : FpfInvolution (bCount w₁) → Prop) (P₂ : FpfInvolution (bCount w₂) → Prop),
      (∀ g, P₁ g ↔ P₂ (castFpf (by rw [hw]) g)) →
      fpfMixedWickSumB q w₁ P₁ = fpfMixedWickSumB q w₂ P₂ := by
    intro w₁ w₂ hw P₁ P₂ hiff; subst hw; unfold fpfMixedWickSumB
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : fpfMatches (mixedColor w₁) f
    · rw [dif_pos hf, dif_pos hf]
      by_cases h1 : noIntraMixed w₁ f ∧ P₁ (bRestriction w₁ f hf)
      · rw [if_pos h1, if_pos ⟨h1.1, (hiff _).mp h1.2⟩]
      · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, (hiff _).mpr h2.2⟩)]
    · rw [dif_neg hf, dif_neg hf]
  have hL : fpfMixedWickSumB q (baWord ms) (fun h => fpfConnected (castFpf (bCount_baWord ms) h)) =
      fpfMixedWickSumB q (wsMid ++ [Sum.inl mLast]) (fun h => fpfConnected (castFpf hbc_mid (castFpf hbc_app h))) := by
    refine haux hba_eq _ _ fun g => ?_
    have hc : castFpf (bCount_baWord ms) g =
        castFpf hbc_mid (castFpf hbc_app (castFpf (by rw [hba_eq]) g)) := by
      apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
    rw [hc]
  have hR : fpfMixedWickSumB q (Sum.inl mLast :: wsMid)
        (fun h => fpfConnected (castFpf hbc_mid (castFpf hbc_cons h))) =
      fpfMixedWickSumB q (abWord (ms ∘ finCycPrev))
        (fun h => fpfConnected (castFpf (bCount_abWord (ms ∘ finCycPrev)) h)) := by
    refine haux hab_eq.symm _ _ fun g => ?_
    have hc : castFpf hbc_mid (castFpf hbc_cons g) =
        castFpf (bCount_abWord (ms ∘ finCycPrev)) (castFpf (by rw [hab_eq.symm]) g) := by
      apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
    rw [hc]
  rw [hL, ← hshift, hR, fpfMixedWickSumB_abWord_connected_eq_connectedBCoeff]

end CyclicRotation

/-! ### Section 2: `connectedBCoeff` as an exact `qLaw^r` integral of `nativeBCumulantDensity` -/

section ConnectedBIntegral

/-- A.e. support of the product measure `Measure.pi (fun _ : Fin r => qLaw hl)` on `[-a, a]^r`. -/
theorem qLaw_pi_ae_mem_Icc {lam : ℝ} (hl : 0 < lam) (r : ℕ) :
    ∀ᵐ xs ∂(Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ)),
      ∀ s : Fin r, xs s ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  have hcoord : ∀ s : Fin r, ∀ᵐ xs ∂(Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ)),
      xs s ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun s => by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin r => (qLaw hl : Measure ℝ)) s
    exact hmp.quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  exact ae_all_iff.mpr hcoord

/-- Continuous functions on `[-a, a]^r` are integrable against `Measure.pi (fun _ => qLaw hl)`. -/
theorem qLaw_pi_integrable_of_continuousOn {lam : ℝ} (hl : 0 < lam) {r : ℕ}
    {g : (Fin r → ℝ) → ℝ}
    (hcont : ContinuousOn g (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    Integrable g (Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ)) := by
  let K : Set (Fin r → ℝ) := Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hK_ne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by linarith [(bohr_raw_radius_lt_wall hl).1], (bohr_raw_radius_lt_wall hl).1.le⟩⟩
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont
  haveI : ∀ _ : Fin r, IsProbabilityMeasure (qLaw hl : Measure ℝ) := fun _ => inferInstance
  refine Integrable.mono' (integrable_const M) ?_ ?_
  · exact ((aestronglyMeasurable_indicator_iff hK_meas).mpr
      (hcont.aestronglyMeasurable hK_meas)).congr (by
        filter_upwards [qLaw_pi_ae_mem_Icc hl r] with xs hxs
        exact Set.indicator_of_mem (show xs ∈ K from fun s _ => hxs s) g)
  · filter_upwards [qLaw_pi_ae_mem_Icc hl r] with xs hxs
    exact hM xs (fun s _ => hxs s)

/-- Exact integral formula for `connectedBCoeff` via `nativeBCumulantDensity` and `qHermitePoly`:
`∫ c_r^B(xs) · ∏ s, H_{ns s}(xs s) dμ^r = connectedBCoeff q ns`. -/
theorem integral_nativeBCumulantDensity_mul_prod_qHermite {lam : ℝ} (hl : 0 < lam)
    {r : ℕ} (ns : Fin r → ℕ) :
    (∫ xs : Fin r → ℝ, nativeBCumulantDensity hl xs *
        (∏ s : Fin r, (qHermitePoly (canonicalHeatQ lam) (ns s)).eval (xs s))
      ∂(Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ))) =
      connectedBCoeff (canonicalHeatQ lam) ns := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let μ : Measure ℝ := qLaw hl
  let μr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μr := inferInstance
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
  let Cns : ℝ := ∏ s : Fin r, Real.sqrt (qFact q (ns s))
  let F : (Fin r → ℕ) → (Fin r → ℝ) → ℝ := fun ms xs =>
    connectedBNormCoeff hl ms * Cns *
      ∏ s : Fin r, (orthoQHermite lam (ms s) (xs s) * orthoQHermite lam (ns s) (xs s))
  -- Step 1: A.e. identity `integrand = ∑' ms, F ms xs`
  have hae : ∀ᵐ xs ∂μr,
      nativeBCumulantDensity hl xs * (∏ s : Fin r, (qHermitePoly q (ns s)).eval (xs s)) =
        ∑' ms : Fin r → ℕ, F ms xs := by
    filter_upwards [qLaw_pi_ae_mem_Icc hl r] with xs hxs
    have hpoly : (∏ s : Fin r, (qHermitePoly q (ns s)).eval (xs s)) =
        Cns * ∏ s : Fin r, orthoQHermite lam (ns s) (xs s) := by
      dsimp only [Cns]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => qHermitePoly_eval_eq_ortho hl (ns s) (hxs s)
    rw [hpoly]; unfold nativeBCumulantDensity
    rw [← tsum_mul_right]
    refine tsum_congr fun ms => ?_
    dsimp only [F]; rw [Finset.prod_mul_distrib]; ring
  rw [integral_congr_ae hae]
  -- Step 2: Uniform integrable majorant to swap `∫` and `∑'` via `MeasureTheory.integral_tsum`
  have hF_int : ∀ ms : Fin r → ℕ, Integrable (F ms) μr := fun ms => by
    refine qLaw_pi_integrable_of_continuousOn hl ?_
    refine continuousOn_const.mul (continuousOn_finset_prod Finset.univ fun s _ => ?_)
    have hc1 : Continuous (fun x : ℝ => orthoQHermite lam (ms s) x) :=
      continuous_const.mul (realHermite_continuous (lam := lam) (ms s))
    have hc2 : Continuous (fun x : ℝ => orthoQHermite lam (ns s) x) :=
      continuous_const.mul (realHermite_continuous (lam := lam) (ns s))
    exact (hc1.mul hc2).comp_continuousOn (continuous_apply s).continuousOn
  let Mns : ℝ := |Cns| * (qHermiteConst lam) ^ r * ∏ s : Fin r, ((ns s : ℝ) + 1)
  have hMns_nn : 0 ≤ Mns := by positivity
  let bound : (Fin r → ℕ) → ℝ := fun ms =>
    (Mns * (doubleFact (r - 1) : ℝ) * (qHermiteConst lam) ^ (2 * r)) *
      ∏ s : Fin r, (((ms s : ℝ) + 1) ^ 2 * q ^ (ms s))
  have hbound_sum : Summable bound :=
    (summable_pi_prod_nonneg (fun _ => by positivity)
      (summable_add_one_pow_mul_geom_nat 2 hq0.le hq1)).mul_left _
  have hnorm_le : ∀ ms : Fin r → ℕ, ∫⁻ xs, ‖F ms xs‖ₑ ∂μr ≤ ENNReal.ofReal (bound ms) := by
    intro ms
    have hpw : ∀ᵐ xs ∂μr, ‖F ms xs‖ ≤ bound ms := by
      filter_upwards [qLaw_pi_ae_mem_Icc hl r] with xs hxs
      rw [Real.norm_eq_abs]; dsimp only [F]
      rw [abs_mul, abs_mul]
      rw [show |∏ s : Fin r, (orthoQHermite lam (ms s) (xs s) * orthoQHermite lam (ns s) (xs s))| =
          ∏ s : Fin r, |orthoQHermite lam (ms s) (xs s) * orthoQHermite lam (ns s) (xs s)| from Finset.abs_prod _ _]
      have h1 := connectedBNormCoeff_abs_le hl ms
      have h2 : (∏ s : Fin r, |orthoQHermite lam (ms s) (xs s) * orthoQHermite lam (ns s) (xs s)|) ≤
          ((qHermiteConst lam) ^ r * ∏ s : Fin r, ((ms s : ℝ) + 1)) *
          ((qHermiteConst lam) ^ r * ∏ s : Fin r, ((ns s : ℝ) + 1)) := by
        simp_rw [abs_mul, Finset.prod_mul_distrib]
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        · calc ∏ s : Fin r, |orthoQHermite lam (ms s) (xs s)|
              ≤ ∏ s : Fin r, (qHermiteConst lam * ((ms s : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => orthoQHermite_abs_le hl (ms s) (hxs s)
            _ = (qHermiteConst lam) ^ r * ∏ s : Fin r, ((ms s : ℝ) + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        · calc ∏ s : Fin r, |orthoQHermite lam (ns s) (xs s)|
              ≤ ∏ s : Fin r, (qHermiteConst lam * ((ns s : ℝ) + 1)) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => orthoQHermite_abs_le hl (ns s) (hxs s)
            _ = (qHermiteConst lam) ^ r * ∏ s : Fin r, ((ns s : ℝ) + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg Cns)) h2
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      refine hmul.trans_eq ?_
      dsimp only [bound, Mns]
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      have hpow2 : (qHermiteConst lam) ^ (2 * r) = (qHermiteConst lam) ^ r * (qHermiteConst lam) ^ r := by
        rw [two_mul, pow_add]
      have hsq : (∏ s : Fin r, ((ms s : ℝ) + 1) ^ 2) =
          (∏ s : Fin r, ((ms s : ℝ) + 1)) * ∏ s : Fin r, ((ms s : ℝ) + 1) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => sq _
      rw [hpow2, hsq]; ring
    calc ∫⁻ xs, ‖F ms xs‖ₑ ∂μr
        ≤ ∫⁻ _xs, ENNReal.ofReal (bound ms) ∂μr :=
          lintegral_mono_ae (hpw.mono fun _ hx => by rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (bound ms) := by rw [lintegral_const, measure_univ, mul_one]
  have htsum_ne_top : (∑' ms : Fin r → ℕ, ∫⁻ xs, ‖F ms xs‖ₑ ∂μr) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hnorm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ms => by dsimp only [bound]; positivity) hbound_sum]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum (fun ms => (hF_int ms).aestronglyMeasurable) htsum_ne_top]
  -- Step 3: Evaluate each `ms`-term via Fubini (`integral_fintype_prod_eq_prod`) + `orthoQHermite_orthog`!
  have hterm : ∀ ms : Fin r → ℕ, (∫ xs, F ms xs ∂μr) =
      if ms = ns then connectedBCoeff q ns else 0 := by
    intro ms
    dsimp only [F]
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin r => μ)
      (f := fun s x => orthoQHermite lam (ms s) x * orthoQHermite lam (ns s) x)]
    dsimp only [μ]
    simp_rw [orthoQHermite_orthog hl]
    by_cases hmn : ms = ns
    · subst hmn
      rw [if_pos rfl]
      have hp1 : (∏ s : Fin r, if ms s = ms s then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun _ _ => if_pos rfl
      rw [hp1, mul_one]
      unfold connectedBNormCoeff
      have hCpos : 0 < Cns := Finset.prod_pos fun s _ => Real.sqrt_pos.mpr (qFact_pos hq0.le (ms s))
      exact div_mul_cancel₀ _ hCpos.ne'
    · rw [if_neg hmn]
      have hex : ∃ s : Fin r, ms s ≠ ns s := Function.ne_iff.mp hmn
      obtain ⟨s₀, hs₀⟩ := hex
      have hp0 : (∏ s : Fin r, if ms s = ns s then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀)
      rw [hp0, mul_zero]
  simp_rw [hterm]
  exact tsum_ite_eq ns _

/-- Rewriting a finite open-leg-weighted sum of `connectedBCoeff` as a `qLaw^r` integral of
`nativeBCumulantDensity` against `∏ s, (condExpPoly q (gs (finCycPrev s))).eval (xs s)`. -/
theorem sum_openLeg_connectedBCoeff_eq_integral {lam : ℝ} (hl : 0 < lam) {r : ℕ} (hr : 0 < r)
    (gs : Fin r → List (ℕ ⊕ Unit)) :
    (∑ ms ∈ (Fintype.piFinset fun s : Fin r => Finset.range (mixedLen (gs s) + 1)),
      (∏ s : Fin r, openLegWeight (canonicalHeatQ lam) (gs s) (ms s)) *
        connectedBCoeff (canonicalHeatQ lam) (ms ∘ finCycPrev)) =
    ∫ xs : Fin r → ℝ, nativeBCumulantDensity hl xs *
      (∏ s : Fin r, (condExpPoly (canonicalHeatQ lam) (gs (finCycPrev s))).eval (xs s))
      ∂(Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ)) := by
  let q := canonicalHeatQ lam
  let μr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r => (qLaw hl : Measure ℝ)
  let S' : Finset (Fin r → ℕ) :=
    Fintype.piFinset fun s : Fin r => Finset.range (mixedLen (gs (finCycPrev s)) + 1)
  have hexpand : ∀ xs : Fin r → ℝ,
      nativeBCumulantDensity hl xs * (∏ s : Fin r, (condExpPoly q (gs (finCycPrev s))).eval (xs s)) =
      ∑ ns ∈ S', (∏ s : Fin r, openLegWeight q (gs (finCycPrev s)) (ns s)) *
        (nativeBCumulantDensity hl xs * ∏ s : Fin r, (qHermitePoly q (ns s)).eval (xs s)) := by
    intro xs
    have hprod : (∏ s : Fin r, (condExpPoly q (gs (finCycPrev s))).eval (xs s)) =
        ∑ ns ∈ S', ∏ s : Fin r, openLegWeight q (gs (finCycPrev s)) (ns s) * (qHermitePoly q (ns s)).eval (xs s) := by
      have h1 : ∀ s : Fin r, (condExpPoly q (gs (finCycPrev s))).eval (xs s) =
          ∑ m ∈ Finset.range (mixedLen (gs (finCycPrev s)) + 1),
            openLegWeight q (gs (finCycPrev s)) m * (qHermitePoly q m).eval (xs s) := by
        intro s; unfold condExpPoly; rw [Polynomial.eval_finset_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.eval_smul, smul_eq_mul]
      simp_rw [h1]
      exact Finset.prod_univ_sum (t := fun s : Fin r => Finset.range (mixedLen (gs (finCycPrev s)) + 1))
        (f := fun s m => openLegWeight q (gs (finCycPrev s)) m * (qHermitePoly q m).eval (xs s))
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ns _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hexpand_fn :
      (fun xs : Fin r → ℝ => nativeBCumulantDensity hl xs * (∏ s : Fin r, (condExpPoly q (gs (finCycPrev s))).eval (xs s))) =
      fun xs : Fin r → ℝ => ∑ ns ∈ S', (∏ s : Fin r, openLegWeight q (gs (finCycPrev s)) (ns s)) *
        (nativeBCumulantDensity hl xs * ∏ s : Fin r, (qHermitePoly q (ns s)).eval (xs s)) :=
    funext hexpand
  rw [hexpand_fn]
  have hint : ∀ ns ∈ S', Integrable (fun xs : Fin r → ℝ =>
      (∏ s : Fin r, openLegWeight q (gs (finCycPrev s)) (ns s)) *
        (nativeBCumulantDensity hl xs * ∏ s : Fin r, (qHermitePoly q (ns s)).eval (xs s))) μr := by
    intro ns _
    refine (qLaw_pi_integrable_of_continuousOn hl ?_).const_mul _
    -- Continuity of `nativeBCumulantDensity hl` on `[-a, a]^r` via Lipschitz bound!
    have hcontB : ContinuousOn (nativeBCumulantDensity hl)
        (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      intro xs hxs
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let L : ℝ := nativeBCumulantLip lam r + 1
      have hL : 0 < L := by
        dsimp only [L]
        unfold nativeBCumulantLip
        have ha := (bohr_raw_radius_lt_wall hl).1
        have hB := (canonical_heat_pochhammer_range lam hl).1
        have hqC := (qHermiteConst_pos hl).le
        have hq_nn : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
        have hsum_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * (canonicalHeatQ lam) ^ n :=
          tsum_nonneg fun _ => by positivity
        positivity
      refine ⟨ε / (L * (r + 1)), by positivity, fun ys hys hdist => ?_⟩
      rw [Real.dist_eq]
      have hlip := nativeBCumulantDensity_lipschitz hl (fun s => hys s (Set.mem_univ _)) (fun s => hxs s (Set.mem_univ _))
      have hsum_le : (∑ s : Fin r, |ys s - xs s|) ≤ (r : ℝ) * dist ys xs := by
        calc ∑ s : Fin r, |ys s - xs s|
            ≤ ∑ _s : Fin r, dist ys xs :=
              Finset.sum_le_sum fun s _ => by simpa [Real.dist_eq] using dist_le_pi_dist ys xs s
          _ = (r : ℝ) * dist ys xs := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc |nativeBCumulantDensity hl ys - nativeBCumulantDensity hl xs|
          ≤ nativeBCumulantLip lam r * ∑ s : Fin r, |ys s - xs s| := hlip
        _ ≤ L * ((r : ℝ) * dist ys xs) := by
            have hnn1 : 0 ≤ nativeBCumulantLip lam r := by
              unfold nativeBCumulantLip
              have ha := (bohr_raw_radius_lt_wall hl).1
              have hB := (canonical_heat_pochhammer_range lam hl).1
              have hqC := (qHermiteConst_pos hl).le
              have hq_nn : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
              have hsum_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * (canonicalHeatQ lam) ^ n :=
                tsum_nonneg fun _ => by positivity
              positivity
            nlinarith [Finset.sum_nonneg (s := Finset.univ) fun s _ => abs_nonneg (ys s - xs s)]
        _ < L * ((r + 1) * (ε / (L * (r + 1)))) := by
            have hr1 : (r : ℝ) * dist ys xs < ((r : ℝ) + 1) * (ε / (L * ((r : ℝ) + 1))) := by
              have hnn : 0 ≤ dist ys xs := dist_nonneg
              have hpos2 : 0 < ε / (L * ((r : ℝ) + 1)) := by positivity
              nlinarith
            exact mul_lt_mul_of_pos_left hr1 hL
        _ = ε := by field_simp
    refine hcontB.mul (continuousOn_finset_prod Finset.univ fun s _ => ?_)
    exact (Polynomial.continuous _).comp_continuousOn (continuous_apply s).continuousOn
  rw [integral_finset_sum S' hint]
  dsimp only [μr, q]
  simp_rw [integral_const_mul, integral_nativeBCumulantDensity_mul_prod_qHermite hl]
  -- Reindex `ms ↦ ms ∘ finCycPrev` via `finCycEquiv`!
  refine Finset.sum_nbij (fun ms => ms ∘ finCycPrev) ?_ ?_ ?_ ?_
  · intro ms hms
    refine Fintype.mem_piFinset.mpr fun s => Fintype.mem_piFinset.mp hms (finCycPrev s)
  · intro ms₁ _ ms₂ _ h
    funext s
    have := congrFun h (finCycNext s)
    simpa [Function.comp_apply, finCycPrev_finCycNext] using this
  · intro ns hns
    refine ⟨ns ∘ finCycNext, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun s => ?_), ?_⟩
    · have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hns) (finCycNext s)
      simpa [Function.comp_apply, finCycPrev_finCycNext] using h1
    · funext s; simp only [Function.comp_apply, finCycNext_finCycPrev]
  · intro ms _
    congr 1
    exact (Fintype.prod_equiv (finCycEquiv r).symm _ _ (fun _ => rfl)).symm

end ConnectedBIntegral

/-! ### Section 3: `qLaw` `q`-Hermite completeness, `condExpPoly` append factorization, and outer-block decomposition -/

section OuterBlockDecomp

/-- Helper: integrability of a pointwise product `fun x => f x * g x` of continuous functions on `[-a, a]`. -/
private theorem qLaw_integrable_mul_of_continuousOn {lam : ℝ} (hl : 0 < lam) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg : ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    Integrable (fun x => f x * g x) (qLaw hl : Measure ℝ) :=
  qLaw_integrable_of_continuousOn hl (hf.mul hg)

/-- Completeness of `qHermitePoly` in `L²(qLaw hl)` for functions continuous on `[-a, a]`:
if `∫ H_m(x) f(x) dμ = ∫ H_m(x) g(x) dμ` for all `m : ℕ`, then `f =ᵐ[qLaw hl] g`! -/
theorem ae_eq_of_integral_qHermite_eq {lam : ℝ} (hl : 0 < lam) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg : ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (heq : ∀ m : ℕ,
      (∫ x, (qHermitePoly (canonicalHeatQ lam) m).eval x * f x ∂(qLaw hl : Measure ℝ)) =
      (∫ x, (qHermitePoly (canonicalHeatQ lam) m).eval x * g x ∂(qLaw hl : Measure ℝ))) :
    f =ᵐ[(qLaw hl : Measure ℝ)] g := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let h : ℝ → ℝ := fun x => f x - g x
  have hh_cont : ContinuousOn h (Set.Icc (-a) a) := hf.sub hg
  have hh_orth_H : ∀ m : ℕ, (∫ x, (qHermitePoly q m).eval x * h x ∂μ) = 0 := fun m => by
    have hmul : (fun x => (qHermitePoly q m).eval x * h x) =
        fun x => (qHermitePoly q m).eval x * f x - (qHermitePoly q m).eval x * g x := by
      funext x; dsimp only [h]; ring
    rw [hmul, integral_sub
      (qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn hf)
      (qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn hg),
      heq m, sub_self]
  have hh_orth_poly : ∀ P : Polynomial ℝ, (∫ x, P.eval x * h x ∂μ) = 0 := fun P => by
    have hrec := qHermiteCoeffs_reconstruct q P.natDegree P le_rfl
    conv_lhs => rw [hrec]
    have hrew : (fun x => (∑ k : Fin (P.natDegree + 1),
        Polynomial.C ((qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm)) *
          qHermitePoly q k.val).eval x * h x) =
      fun x => ∑ k : Fin (P.natDegree + 1),
        (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
          ((qHermitePoly q k.val).eval x * h x) := by
      funext x; rw [Polynomial.eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hrew, integral_finset_sum Finset.univ (fun k _ =>
      (qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn hh_cont).const_mul _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, hh_orth_H k.val, mul_zero]
  -- By Weierstrass on `[-a, a]`, `∫ h(x)^2 dμ ≤ ε` for every `ε > 0`, hence `= 0`!
  have hsq_int : Integrable (fun x => (h x) ^ 2) μ :=
    qLaw_integrable_of_continuousOn hl (hh_cont.pow 2)
  have hsq_le0 : (∫ x, (h x) ^ 2 ∂μ) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let hC : C(Set.Icc (-a) a, ℝ) := ⟨fun x => h x.1, hh_cont.restrict⟩
    have hM : 0 < ‖hC‖ + 1 := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-a) a hC (ε / (‖hC‖ + 1)) (div_pos hε hM)
    have hdiff : (∫ x, (h x) ^ 2 ∂μ) = ∫ x, (h x - P.eval x) * h x ∂μ := by
      have hsub : (fun x => (h x - P.eval x) * h x) = fun x => (h x) ^ 2 - P.eval x * h x := by
        funext x; ring
      rw [hsub, integral_sub hsq_int
        (qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn hh_cont),
        hh_orth_poly P, sub_zero]
    rw [hdiff]
    have hbd : ∀ᵐ x ∂μ, (h x - P.eval x) * h x ≤ ε := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      have h1 : |h x - P.eval x| ≤ ε / (‖hC‖ + 1) := by
        have hlt := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-a) a) - hC) ⟨x, hx⟩
        have hlt2 : ‖(P.toContinuousMapOn (Set.Icc (-a) a) - hC) ⟨x, hx⟩‖ ≤ ε / (‖hC‖ + 1) :=
          hlt.trans hP.le
        simpa [Real.norm_eq_abs, hC, abs_sub_comm] using hlt2
      have h2 : |h x| ≤ ‖hC‖ := by
        simpa [Real.norm_eq_abs, hC] using ContinuousMap.norm_coe_le_norm hC ⟨x, hx⟩
      calc (h x - P.eval x) * h x
          ≤ |(h x - P.eval x) * h x| := le_abs_self _
        _ = |h x - P.eval x| * |h x| := abs_mul _ _
        _ ≤ (ε / (‖hC‖ + 1)) * ‖hC‖ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ (ε / (‖hC‖ + 1)) * (‖hC‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε hM.ne'
    calc (∫ x, (h x - P.eval x) * h x ∂μ)
        ≤ ∫ _x, ε ∂μ := integral_mono_ae
          (qLaw_integrable_of_continuousOn hl ((hh_cont.sub (Polynomial.continuous _).continuousOn).mul hh_cont))
          (integrable_const ε) hbd
      _ = ε := by simp
  have hsq_eq0 : (∫ x, (h x) ^ 2 ∂μ) = 0 :=
    le_antisymm hsq_le0 (integral_nonneg fun _ => sq_nonneg _)
  have hsq_ae0 : (fun x => (h x) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_int).mp hsq_eq0
  filter_upwards [hsq_ae0] with x hx
  have h0 : h x = 0 := sq_eq_zero_iff.mp hx
  linarith [show f x - g x = 0 from h0]

/-- Right-append factorization of `condExpPoly`:
`(condExpPoly q (wsM ++ [Sum.inl n])).eval =ᵐ[qLaw hl] fun x => H_n(x) * (condExpPoly q wsM).eval x`! -/
theorem condExpPoly_append_inl_ae {lam : ℝ} (hl : 0 < lam) (wsM : List (ℕ ⊕ Unit)) (n : ℕ) :
    (fun x => (condExpPoly (canonicalHeatQ lam) (wsM ++ [Sum.inl n])).eval x) =ᵐ[(qLaw hl : Measure ℝ)]
      (fun x => (qHermitePoly (canonicalHeatQ lam) n).eval x *
        (condExpPoly (canonicalHeatQ lam) wsM).eval x) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  refine ae_eq_of_integral_qHermite_eq hl (Polynomial.continuous _).continuousOn
    ((Polynomial.continuous _).mul (Polynomial.continuous _)).continuousOn fun m₀ => ?_
  rw [integral_qHermite_mul_condExpPoly hl (wsM ++ [Sum.inl n]) m₀]
  -- Expand `H_{m₀} * H_n` in the `q`-Hermite basis via `qHermiteCoeffs_reconstruct`!
  let P : Polynomial ℝ := qHermitePoly q m₀ * qHermitePoly q n
  have hrec := qHermiteCoeffs_reconstruct q P.natDegree P le_rfl
  have hR_int : (∫ x, (qHermitePoly q m₀).eval x *
        ((qHermitePoly q n).eval x * (condExpPoly q wsM).eval x) ∂(qLaw hl : Measure ℝ)) =
      synchronizedTrace (nativeQ q) (evalPolyA (c := 2) P * mixedAlg q wsM) := by
    have hmul : (fun x => (qHermitePoly q m₀).eval x * ((qHermitePoly q n).eval x * (condExpPoly q wsM).eval x)) =
        fun x => ∑ k : Fin (P.natDegree + 1),
          (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
            ((qHermitePoly q k.val).eval x * (condExpPoly q wsM).eval x) := by
      funext x
      have hPx : (qHermitePoly q m₀).eval x * (qHermitePoly q n).eval x = P.eval x := (Polynomial.eval_mul).symm
      rw [← mul_assoc, hPx]
      conv_lhs => rw [hrec]
      rw [Polynomial.eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hmul, integral_finset_sum Finset.univ (fun k _ =>
      (qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn (Polynomial.continuous _).continuousOn).const_mul _)]
    have hterm_eq : ∀ k : Fin (P.natDegree + 1),
        (∫ x, (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
            ((qHermitePoly q k.val).eval x * (condExpPoly q wsM).eval x) ∂(qLaw hl)) =
          (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) *
            synchronizedTrace (nativeQ q) (qHermiteAlg (c := 2) q k.val * mixedAlg q wsM) := by
      intro k
      rw [integral_const_mul]
      exact congrArg (_ * ·) (integral_qHermite_mul_condExpPoly hl wsM k.val)
    simp_rw [hterm_eq]
    have hPalg : evalPolyA (c := 2) P = ∑ k : Fin (P.natDegree + 1),
        (qHermiteCoeffs q P.natDegree P).get (k.cast (qHermiteCoeffs_length q P.natDegree P).symm) •
          qHermiteAlg (c := 2) q k.val := by
      conv_lhs => rw [hrec]
      unfold evalPolyA; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact congrArg (_ • ·) (evalPolyA_qHermitePoly q k.val)
    rw [hPalg, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
  rw [hR_int]
  have hP_eval : evalPolyA (c := 2) P = qHermiteAlg (c := 2) q n * qHermiteAlg (c := 2) q m₀ := by
    dsimp only [P]; rw [mul_comm, evalPolyA, map_mul]
    exact congrArg₂ (· * ·) (evalPolyA_qHermitePoly q n) (evalPolyA_qHermitePoly q m₀)
  have hMA : mixedAlg q (wsM ++ [Sum.inl n]) = mixedAlg q wsM * qHermiteAlg (c := 2) q n := by
    rw [mixedAlg_append]; simp [mixedAlg]
  rw [hMA, hP_eval, ← mul_assoc, mul_assoc (qHermiteAlg (c := 2) q n)]
  exact synchronized_trace_cyclic (nativeQ q) (nativeQ_mem_Icc hq0.le hq1.le) (nativeQ_symm q)
    (qHermiteAlg (c := 2) q m₀ * mixedAlg q wsM) (qHermiteAlg (c := 2) q n)

/-- Every element `outerIdx V s` lies in `V`. -/
theorem outerIdx_mem {n : ℕ} (V : Finset (Fin n)) (s : Fin V.card) : outerIdx V s ∈ V :=
  (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)

/-- Every element `i ∈ V` is `outerIdx V s` for some `s : Fin V.card`. -/
theorem exists_outerIdx_of_mem {n : ℕ} (V : Finset (Fin n)) {i : Fin n} (hi : i ∈ V) :
    ∃ s : Fin V.card, outerIdx V s = i := by
  have hm : i ∈ outerSorted V := (Finset.mem_sort (· ≤ ·)).mpr hi
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hm
  exact ⟨idx.cast (outerSorted_length V), (congrArg (outerSorted V).get (Fin.ext rfl)).trans hidx⟩

/-- If `0 ∈ V ⊆ Fin (k + 1)`, then `outerIdx V ⟨0, _⟩ = 0`. -/
theorem outerIdx_zero_eq_zero {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) :
    outerIdx V ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ = ⟨0, Nat.succ_pos k⟩ := by
  obtain ⟨s, hs⟩ := exists_outerIdx_of_mem V h0
  have hle : outerIdx V ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ ≤ outerIdx V s :=
    (outerIdx_strictMono V).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [hs] at hle
  exact le_antisymm hle (Fin.zero_le _)

/-- Polymorphic gap subword extraction `gapSubfun V fs s : Fin (gapLen V s) → α`. -/
def gapSubfun {α : Type*} {k : ℕ} (V : Finset (Fin k)) (fs : Fin k → α) (s : Fin V.card) :
    Fin (gapLen V s) → α :=
  fun t => fs ⟨gapStart V s + 1 + t.val, by
    have h2 := gapEnd_le V s
    have ht := t.isLt
    unfold gapLen at ht
    omega⟩

/-- The `s`-th gap word inside `baWord (ns ∘ finCycNext)` determined by outer block `V ⊆ Fin (k + 1)`:
`abWord (gapSubfun V ns s) ++ [Sum.inl (ns (gapRightIdx (Nat.succ_pos k) V s))]`. -/
def gapBAWord {k : ℕ} (V : Finset (Fin (k + 1))) (ns : Fin (k + 1) → ℕ) (s : Fin V.card) :
    List (ℕ ⊕ Unit) :=
  abWord (gapSubfun V ns s) ++ [Sum.inl (ns (gapRightIdx (Nat.succ_pos k) V s))]

theorem bCount_gapBAWord {k : ℕ} (V : Finset (Fin (k + 1))) (ns : Fin (k + 1) → ℕ) (s : Fin V.card) :
    bCount (gapBAWord V ns s) = gapLen V s := by
  unfold gapBAWord
  rw [bCount_append, bCount_abWord, bCount_inl, add_zero]

theorem chunkBOffset_gapBAWord_eq_gapStart {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (ns : Fin (k + 1) → ℕ) (s : Fin V.card) :
    chunkBOffset (List.ofFn (gapBAWord V ns)) s.val = gapStart V s := by
  rcases s with ⟨m, hm⟩
  induction m with
  | zero =>
    unfold chunkBOffset gapStart
    simp only [List.take_zero, List.map_nil, List.sum_nil]
    have h0idx := outerIdx_zero_eq_zero V h0
    exact (congrArg Fin.val h0idx).symm
  | succ j ih =>
    have hj : j < V.card := Nat.lt_of_succ_lt hm
    have htake : (List.ofFn (gapBAWord V ns)).take (j + 1) =
        (List.ofFn (gapBAWord V ns)).take j ++ [gapBAWord V ns ⟨j, hj⟩] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj),
        Option.toList_some, List.getElem_ofFn]
    unfold chunkBOffset
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change chunkBOffset (List.ofFn (gapBAWord V ns)) j + (1 + bCount (gapBAWord V ns ⟨j, hj⟩)) = _
    rw [ih hj, bCount_gapBAWord]
    have hlt := gapStart_lt_gapEnd V ⟨j, hj⟩
    have hend : gapEnd V ⟨j, hj⟩ = gapStart V ⟨j + 1, hm⟩ := by
      unfold gapEnd gapStart; rw [dif_pos hm]
    unfold gapLen; omega

/-- `chunkWord (List.ofFn (gapBAWord V ns))` is LITERALLY `baWord (ns ∘ finCycNext)`! -/
theorem chunkWord_gapBAWord_eq_baWord_cycNext {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (ns : Fin (k + 1) → ℕ) :
    chunkWord (List.ofFn (gapBAWord V ns)) = baWord (ns ∘ finCycNext) := by
  -- Show for every `m ≤ V.card` that the first `m` chunks equal the prefix of `baWord (ns ∘ finCycNext)` of length `2 * end_m`!
  let endPos (m : ℕ) (hm : m ≤ V.card) : ℕ :=
    if hlt : m < V.card then (outerIdx V ⟨m, hlt⟩).val else k + 1
  have hend_le : ∀ m (hm : m ≤ V.card), endPos m hm ≤ k + 1 := by
    intro m hm; dsimp only [endPos]; split_ifs with hlt
    · exact (outerIdx V ⟨m, hlt⟩).isLt.le
    · exact le_rfl
  have hprefix : ∀ (m : ℕ) (hm : m ≤ V.card),
      chunkWord ((List.ofFn (gapBAWord V ns)).take m) =
        (List.ofFn fun i : Fin (endPos m hm) =>
          [Sum.inr (), Sum.inl ((ns ∘ finCycNext) ⟨i.val, lt_of_lt_of_le i.isLt (hend_le m hm)⟩)]).flatten := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0pos : endPos 0 hm = 0 := by
        dsimp only [endPos]
        have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        rw [dif_pos hr]
        exact congrArg Fin.val (outerIdx_zero_eq_zero V h0)
      simp [chunkWord, h0pos]
    | succ j ih =>
      intro hm
      have hj : j < V.card := Nat.lt_of_succ_le hm
      have htake : (List.ofFn (gapBAWord V ns)).take (j + 1) =
          (List.ofFn (gapBAWord V ns)).take j ++ [gapBAWord V ns ⟨j, hj⟩] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj),
          Option.toList_some, List.getElem_ofFn]
      rw [htake, chunkWord_append, ih hj.le]
      have hchunk1 : chunkWord [gapBAWord V ns ⟨j, hj⟩] = Sum.inr () :: gapBAWord V ns ⟨j, hj⟩ := by
        simp [chunkWord]
      rw [hchunk1]
      -- Identify `endPos j hj.le = gapStart V ⟨j, hj⟩` and `endPos (j + 1) hm = gapEnd V ⟨j, hj⟩`!
      have hej : endPos j hj.le = gapStart V ⟨j, hj⟩ := by dsimp only [endPos]; rw [dif_pos hj]; rfl
      have hej1 : endPos (j + 1) hm = gapEnd V ⟨j, hj⟩ := by dsimp only [endPos, gapEnd]
      have hlt_j : gapStart V ⟨j, hj⟩ < gapEnd V ⟨j, hj⟩ := gapStart_lt_gapEnd V ⟨j, hj⟩
      have hle_j : gapEnd V ⟨j, hj⟩ ≤ k + 1 := gapEnd_le V ⟨j, hj⟩
      -- Show `Sum.inr () :: gapBAWord V ns ⟨j, hj⟩` equals the `Fin (gapEnd - gapStart)` segment of `baWord (ns ∘ finCycNext)`!
      have hseg : Sum.inr () :: gapBAWord V ns ⟨j, hj⟩ =
          (List.ofFn fun t : Fin (gapEnd V ⟨j, hj⟩ - gapStart V ⟨j, hj⟩) =>
            [Sum.inr (), Sum.inl ((ns ∘ finCycNext) ⟨gapStart V ⟨j, hj⟩ + t.val, by omega⟩)]).flatten := by
        unfold gapBAWord
        have hlen_sub : gapEnd V ⟨j, hj⟩ - gapStart V ⟨j, hj⟩ = gapLen V ⟨j, hj⟩ + 1 := by
          unfold gapLen; omega
        have hgen_seg : ∀ (g : ℕ) (f : Fin (g + 1) → ℕ),
            Sum.inr () :: ((List.ofFn fun t : Fin g => [Sum.inl (f ⟨t.val, by omega⟩), Sum.inr ()]).flatten ++
              [Sum.inl (f ⟨g, Nat.lt_succ_self g⟩)]) =
            (List.ofFn fun t : Fin (g + 1) => [Sum.inr (), Sum.inl (f t)]).flatten := by
          intro g
          induction g with
          | zero => intro f; simp
          | succ u ihu =>
            intro f
            rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.flatten_cons]
            have h := ihu (fun t => f t.succ)
            simp only [List.cons_append, List.nil_append, Fin.val_zero, Fin.val_succ] at h ⊢
            exact congrArg (Sum.inr () :: ·) (congrArg (Sum.inl (f 0) :: ·) h)
        let fseg : Fin (gapLen V ⟨j, hj⟩ + 1) → ℕ := fun t =>
          (ns ∘ finCycNext) ⟨gapStart V ⟨j, hj⟩ + t.val, by unfold gapLen at *; omega⟩
        have hstep := hgen_seg (gapLen V ⟨j, hj⟩) fseg
        have h1 : abWord (gapSubfun V ns ⟨j, hj⟩) =
            (List.ofFn fun t : Fin (gapLen V ⟨j, hj⟩) => [Sum.inl (fseg ⟨t.val, by omega⟩), Sum.inr ()]).flatten := by
          unfold abWord
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn, fseg, Function.comp_apply, gapSubfun]
          congr 2; congr 1
          apply Fin.ext
          change gapStart V ⟨j, hj⟩ + 1 + i = (gapStart V ⟨j, hj⟩ + i + 1) % (k + 1)
          have hilt : i < gapLen V ⟨j, hj⟩ := by simp at hi1; exact hi1
          have hlt_k : gapStart V ⟨j, hj⟩ + i + 1 < k + 1 := by unfold gapLen at hilt; omega
          rw [Nat.mod_eq_of_lt hlt_k]; omega
        have h2 : ns (gapRightIdx (Nat.succ_pos k) V ⟨j, hj⟩) =
            fseg ⟨gapLen V ⟨j, hj⟩, Nat.lt_succ_self _⟩ := by
          dsimp only [fseg, Function.comp_apply]
          congr 1; apply Fin.ext
          unfold gapRightIdx finCycNext
          have hgap_add : gapStart V ⟨j, hj⟩ + gapLen V ⟨j, hj⟩ + 1 = gapEnd V ⟨j, hj⟩ := by
            unfold gapLen; omega
          split_ifs with hnext
          · have hv : gapStart V ⟨j, hj⟩ + gapLen V ⟨j, hj⟩ + 1 = (outerIdx V ⟨j + 1, hnext⟩).val := by
              rw [hgap_add]; unfold gapEnd; rw [dif_pos hnext]
            change (outerIdx V ⟨j + 1, hnext⟩).val = (gapStart V ⟨j, hj⟩ + gapLen V ⟨j, hj⟩ + 1) % (k + 1)
            rw [hv, Nat.mod_eq_of_lt (outerIdx V ⟨j + 1, hnext⟩).isLt]
          · have hv : gapStart V ⟨j, hj⟩ + gapLen V ⟨j, hj⟩ + 1 = k + 1 := by
              rw [hgap_add]; unfold gapEnd; rw [dif_neg hnext]
            change 0 = (gapStart V ⟨j, hj⟩ + gapLen V ⟨j, hj⟩ + 1) % (k + 1)
            rw [hv, Nat.mod_self]
        rw [h1, h2, hstep]
        -- Reindex `Fin (gapLen + 1)` to `Fin (gapEnd - gapStart)`
        congr 1
        refine List.ext_getElem (by simp [hlen_sub]) fun i hi1 hi2 => ?_
        simp only [List.getElem_ofFn, fseg]
      rw [hseg, ← List.flatten_append]
      congr 1
      refine List.ext_getElem (by simp [hej, hej1]; omega) fun i hi1 hi2 => ?_
      simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
      split_ifs with hlti
      · rfl
      · congr 2; congr 1; congr 1; apply Fin.ext; dsimp only; omega
  have hfull := hprefix V.card le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at hfull
  have hend_full : endPos V.card le_rfl = k + 1 := by dsimp only [endPos]; rw [dif_neg (lt_irrefl _)]
  rw [hfull]
  unfold baWord
  congr 1
  refine List.ext_getElem (by simp [hend_full]) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn]

/-- **Exact outer-block decomposition of `synchronizedTrace (nativeQ q) (mixedAlg q (abWord ns))`!** -/
theorem synchronizedTrace_abWord_outerBlock_decomp {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (ns : Fin (k + 1) → ℕ) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam)) (mixedAlg (canonicalHeatQ lam) (abWord ns)) =
      ∑ V ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
          (fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V),
        ∫ xs : Fin V.card → ℝ, nativeBCumulantDensity hl xs *
          (∏ s : Fin V.card,
            (qHermitePoly (canonicalHeatQ lam) (ns (outerIdx V s))).eval (xs s) *
              (condExpPoly (canonicalHeatQ lam) (abWord (gapSubfun V ns (finCycPrev s)))).eval (xs s))
          ∂(Measure.pi fun _ : Fin V.card => (qLaw hl : Measure ℝ)) := by
  classical
  let q := canonicalHeatQ lam
  let S0 : Finset (Finset (Fin (k + 1))) :=
    (Finset.univ : Finset (Finset (Fin (k + 1)))).filter
      fun V => (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V
  rw [synchronizedTrace_abWord_eq_baWord hl ns]
  have hba_wick : synchronizedTrace (nativeQ q) (mixedAlg q (baWord (ns ∘ finCycNext))) =
      fpfMixedWickSumB q (baWord (ns ∘ finCycNext)) (fun _ => True) := by
    rw [synchronizedTrace_mixedAlg_eq_fpfMixedWickSum, fpfMixedWickSumB_true]
  rw [show (fun i => ns (finCycNext i)) = ns ∘ finCycNext from rfl, hba_wick]
  -- Partition `fpfMixedWickSumB q (baWord (ns ∘ finCycNext)) (fun _ => True)` by `fpfComp0`!
  have hpart : fpfMixedWickSumB q (baWord (ns ∘ finCycNext)) (fun _ => True) =
      ∑ V ∈ S0, fpfMixedWickSumB q (baWord (ns ∘ finCycNext))
        (fun g => fpfComp0 (castFpf (bCount_baWord (ns ∘ finCycNext)) g) = V) := by
    unfold fpfMixedWickSumB
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : fpfMatches (mixedColor (baWord (ns ∘ finCycNext))) f
    · rw [dif_pos hf]
      simp_rw [dif_pos hf]
      by_cases hni : noIntraMixed (baWord (ns ∘ finCycNext)) f
      · rw [if_pos ⟨hni, trivial⟩]
        let V₀ := fpfComp0 (castFpf (bCount_baWord (ns ∘ finCycNext)) (bRestriction _ f hf))
        have hV₀_mem : V₀ ∈ S0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem_fpfComp0 _⟩
        rw [Finset.sum_eq_single V₀]
        · rw [if_pos ⟨hni, rfl⟩]
        · intro V _ hne; rw [if_neg (fun h => hne h.2.symm)]
        · intro hnot; exact (hnot hV₀_mem).elim
      · rw [if_neg (fun h => hni h.1)]
        exact (Finset.sum_eq_zero fun V _ => if_neg (fun h => hni h.1)).symm
    · rw [dif_neg hf]
      exact (Finset.sum_eq_zero fun V _ => dif_neg hf).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun V hV => ?_
  have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V := (Finset.mem_filter.mp hV).2
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let gs := gapBAWord V ns
  let cs := List.ofFn gs
  have hword_eq : baWord (ns ∘ finCycNext) = chunkWord cs :=
    (chunkWord_gapBAWord_eq_baWord_cycNext V h0 ns).symm
  -- Step 1: Identify the `fpfComp0 = V` predicate with `chunksPred cs (fun h => fpfConnected (castFpf _ h))`!
  have hstep1 : fpfMixedWickSumB q (baWord (ns ∘ finCycNext))
        (fun g => fpfComp0 (castFpf (bCount_baWord (ns ∘ finCycNext)) g) = V) =
      fpfMixedWickSumB q (chunkWord cs)
        (chunksPred cs (fun h => fpfConnected (castFpf (List.length_ofFn (f := gs)) h))) := by
    have haux : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂)
        (P₁ : FpfInvolution (bCount w₁) → Prop) [DecidablePred P₁]
        (P₂ : FpfInvolution (bCount w₂) → Prop) [DecidablePred P₂],
        (∀ g, P₁ g ↔ P₂ (castFpf (by rw [hw]) g)) →
        fpfMixedWickSumB q w₁ P₁ = fpfMixedWickSumB q w₂ P₂ := by
      intro w₁ w₂ hw P₁ _ P₂ _ hiff; subst hw; unfold fpfMixedWickSumB
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor w₁) f
      · rw [dif_pos hf, dif_pos hf]
        by_cases h1 : noIntraMixed w₁ f ∧ P₁ (bRestriction w₁ f hf)
        · rw [if_pos h1, if_pos ⟨h1.1, (hiff _).mp h1.2⟩]
        · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, (hiff _).mpr h2.2⟩)]
      · rw [dif_neg hf, dif_neg hf]
    refine haux hword_eq _ _ fun g => ?_
    let gK : FpfInvolution (k + 1) := castFpf (bCount_baWord (ns ∘ finCycNext)) g
    let gC : FpfInvolution (bCount (chunkWord cs)) := castFpf (by rw [hword_eq]) g
    have hbc_cs : bCount (chunkWord cs) = k + 1 := by rw [← hword_eq, bCount_baWord]
    have hgK_eq : gK = castFpf hbc_cs gC := by
      apply Subtype.ext; funext x; apply Fin.ext; simp only [gK, gC, castFpf_apply, Fin.val_cast, Fin.cast_cast]
    rw [fpfComp0_eq_iff gK V h0]
    have hiso_iff : fpfGapsIsolated V gK ↔ chunksBIsolated cs gC := by
      constructor
      · intro h s b hb1 hb2
        let s' : Fin V.card := s.cast List.length_ofFn
        have hoff : chunkBOffset cs s.val = gapStart V s' := by
          simpa [cs, s'] using chunkBOffset_gapBAWord_eq_gapStart V h0 ns s'
        have hget : bCount (cs.get s) = gapLen V s' := by
          simpa [cs, gs, s'] using bCount_gapBAWord V ns s'
        have hend : gapStart V s' + 1 + gapLen V s' = gapEnd V s' := by
          have := gapStart_lt_gapEnd V s'; unfold gapLen; omega
        rw [hoff] at hb1 hb2; rw [hget, hend] at hb2
        have h1 := h s' (b.cast hbc_cs) hb1 hb2
        rw [hoff, hget, hend]
        simpa [hgK_eq, castFpf_apply] using h1
      · intro h s b hb1 hb2
        let s' : Fin cs.length := s.cast List.length_ofFn.symm
        have hoff : chunkBOffset cs s'.val = gapStart V s :=
          chunkBOffset_gapBAWord_eq_gapStart V h0 ns s
        have hget : bCount (cs.get s') = gapLen V s := by
          simpa [cs, gs, s'] using bCount_gapBAWord V ns s
        have hend : gapStart V s + 1 + gapLen V s = gapEnd V s := by
          have := gapStart_lt_gapEnd V s; unfold gapLen; omega
        have h1 := h s' (b.cast hbc_cs.symm) (by rw [hoff]; exact hb1) (by rw [hoff, hget, hend]; exact hb2)
        rw [hoff, hget, hend] at h1
        simpa [hgK_eq, castFpf_apply] using h1
    constructor
    · rintro ⟨hVinv, hconn, hisoK⟩
      have hisoC : chunksBIsolated cs gC := hiso_iff.mp hisoK
      refine ⟨hisoC, ?_⟩
      have hrest : castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC) =
          fpfRestrictSet V gK hVinv := by
        apply Subtype.ext; funext s
        have h1 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction cs gC hisoC (s.cast List.length_ofFn.symm))
        have h2 := congrArg Fin.val (outerIdx_fpfRestrictSet V gK hVinv s)
        have hoff_eq : ∀ t : Fin V.card, (chunkOuterBEmb cs (t.cast List.length_ofFn.symm)).val = (outerIdx V t).val := by
          intro t; change chunkBOffset cs t.val = (outerIdx V t).val
          exact chunkBOffset_gapBAWord_eq_gapStart V h0 ns t
        have harg : (chunkOuterBEmb cs ((chunkOuterRestriction cs gC hisoC).val (s.cast List.length_ofFn.symm))).val =
            (outerIdx V ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s)).val := by
          have := hoff_eq ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s)
          rw [← this]; congr 2; apply Fin.ext; simp [castFpf_apply]
        have hval : (gC.val (chunkOuterBEmb cs (s.cast List.length_ofFn.symm))).val = (gK.val (outerIdx V s)).val := by
          rw [hgK_eq]; simp only [castFpf_apply, Fin.val_cast]
          exact congrArg Fin.val (congrArg gC.val (Fin.ext (hoff_eq s)))
        have heq_oi : outerIdx V ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s) =
            outerIdx V ((fpfRestrictSet V gK hVinv).val s) :=
          Fin.ext (by rw [← harg, h1, hval, ← h2])
        exact (outerIdx_strictMono V).injective heq_oi
      change fpfConnected (castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC))
      rw [hrest]; exact hconn
    · rintro ⟨hisoC, hconn⟩
      have hisoK : fpfGapsIsolated V gK := hiso_iff.mpr hisoC
      have hVinv : ∀ x ∈ V, gK.val x ∈ V := by
        intro x hx
        obtain ⟨s, hs⟩ := exists_outerIdx_of_mem V hx
        have h1 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction cs gC hisoC (s.cast List.length_ofFn.symm))
        have hoff_eq : ∀ t : Fin V.card, (chunkOuterBEmb cs (t.cast List.length_ofFn.symm)).val = (outerIdx V t).val := by
          intro t; change chunkBOffset cs t.val = (outerIdx V t).val
          exact chunkBOffset_gapBAWord_eq_gapStart V h0 ns t
        have hgx : gK.val x = outerIdx V ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s) := by
          apply Fin.ext
          rw [← hs, hgK_eq]; simp only [castFpf_apply, Fin.val_cast]
          have harg : (outerIdx V s).cast hbc_cs.symm = chunkOuterBEmb cs (s.cast List.length_ofFn.symm) :=
            Fin.ext (hoff_eq s).symm
          rw [harg, ← h1]
          let t' : Fin V.card := (castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s
          have ht' : (chunkOuterRestriction cs gC hisoC).val (s.cast List.length_ofFn.symm) = t'.cast List.length_ofFn.symm :=
            Fin.ext (by simp [t', castFpf_apply])
          rw [ht']
          exact hoff_eq t'
        rw [hgx]; exact outerIdx_mem V _
      refine ⟨hVinv, ?_, hisoK⟩
      have hrest : castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC) =
          fpfRestrictSet V gK hVinv := by
        apply Subtype.ext; funext s
        have h1 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction cs gC hisoC (s.cast List.length_ofFn.symm))
        have h2 := congrArg Fin.val (outerIdx_fpfRestrictSet V gK hVinv s)
        have hoff_eq : ∀ t : Fin V.card, (chunkOuterBEmb cs (t.cast List.length_ofFn.symm)).val = (outerIdx V t).val := by
          intro t; change chunkBOffset cs t.val = (outerIdx V t).val
          exact chunkBOffset_gapBAWord_eq_gapStart V h0 ns t
        have harg : (chunkOuterBEmb cs ((chunkOuterRestriction cs gC hisoC).val (s.cast List.length_ofFn.symm))).val =
            (outerIdx V ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s)).val := by
          have := hoff_eq ((castFpf (List.length_ofFn (f := gs)) (chunkOuterRestriction cs gC hisoC)).val s)
          rw [← this]; congr 2; apply Fin.ext; simp [castFpf_apply]
        have hval : (gC.val (chunkOuterBEmb cs (s.cast List.length_ofFn.symm))).val = (gK.val (outerIdx V s)).val := by
          rw [hgK_eq]; simp only [castFpf_apply, Fin.val_cast]
          exact congrArg Fin.val (congrArg gC.val (Fin.ext (hoff_eq s)))
        exact (outerIdx_strictMono V).injective (Fin.ext (by rw [← harg, h1, hval, ← h2]))
      rwa [← hrest]
  -- Step 2: Apply `fpfMixedWickSumB_chunks_eq` + `fpfMixedWickSumB_baWord_connected_eq_connectedBCoeff` + `sum_openLeg_connectedBCoeff_eq_integral`!
  rw [hstep1, fpfMixedWickSumB_chunks_eq q gs fpfConnected]
  simp_rw [fpfMixedWickSumB_baWord_connected_eq_connectedBCoeff q hr]
  rw [sum_openLeg_connectedBCoeff_eq_integral hl hr gs]
  -- Step 3: Factor each `(condExpPoly q (gs (finCycPrev s))).eval (xs s)` a.e. via `condExpPoly_append_inl_ae` + `gapRightIdx_finCycPrev`!
  have hae_prod : ∀ᵐ xs ∂(Measure.pi fun _ : Fin V.card => (qLaw hl : Measure ℝ)),
      nativeBCumulantDensity hl xs * (∏ s : Fin V.card, (condExpPoly q (gs (finCycPrev s))).eval (xs s)) =
      nativeBCumulantDensity hl xs *
        ∏ s : Fin V.card,
          (qHermitePoly q (ns (outerIdx V s))).eval (xs s) *
            (condExpPoly q (abWord (gapSubfun V ns (finCycPrev s)))).eval (xs s) := by
    have hcoord : ∀ s : Fin V.card,
        ∀ᵐ xs ∂(Measure.pi fun _ : Fin V.card => (qLaw hl : Measure ℝ)),
          (condExpPoly q (gs (finCycPrev s))).eval (xs s) =
            (qHermitePoly q (ns (outerIdx V s))).eval (xs s) *
              (condExpPoly q (abWord (gapSubfun V ns (finCycPrev s)))).eval (xs s) := fun s => by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin V.card => (qLaw hl : Measure ℝ)) s
      have hae1 := condExpPoly_append_inl_ae hl (abWord (gapSubfun V ns (finCycPrev s)))
        (ns (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)))
      rw [gapRightIdx_finCycPrev V h0 s] at hae1
      have hgs_eq : gs (finCycPrev s) =
          abWord (gapSubfun V ns (finCycPrev s)) ++ [Sum.inl (ns (outerIdx V s))] := by
        unfold gs gapBAWord; rw [gapRightIdx_finCycPrev V h0 s]
      rw [hgs_eq]
      exact hmp.quasiMeasurePreserving.ae hae1
    filter_upwards [ae_all_iff.mpr hcoord] with xs hxs
    congr 1
    exact Finset.prod_congr rfl fun s _ => hxs s
  exact integral_congr_ae hae_prod

end OuterBlockDecomp

/-! ### Section 4: Exact `RootedCactus` expansion of `condExpPoly`, `synchronizedTrace`, and `Pinch.state` -/

section NativeCactusExpansion

/-- Recursive native conditional cactus function `Φ_T^{cond}(x₀)` for any cumulant density family
`c : {r : ℕ} → (Fin r → ℝ) → ℝ` and test functions `fs : Fin k → ℝ → ℝ`, pinning coordinate `0`
of the root block to `x₀` and integrating over the remaining `r - 1` outer coordinates against `qLaw`. -/
def nativeCactusCondFn {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) :
    {k : ℕ} → RootedCactus k → (Fin k → ℝ → ℝ) → ℝ → ℝ
  | 0, .empty, _, _ => 1
  | _ + 1, .node V _h0 children, fs, x₀ =>
      ∫ ys : Fin (V.card - 1) → ℝ,
        let xs : Fin V.card → ℝ := fun s =>
          if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
        c xs *
          ∏ s : Fin V.card,
            fs (outerIdx V s) (xs s) *
              have _hlt : gapLen V (finCycPrev s) < _ + 1 := gapLen_lt V (finCycPrev s)
              nativeCactusCondFn hl c (children (finCycPrev s))
                (gapSubfun V fs (finCycPrev s)) (xs s)
        ∂(Measure.pi fun _ : Fin (V.card - 1) => (qLaw hl : Measure ℝ))
termination_by k => k

/-- Native scalar cactus value `Φ_T(fs) = ∫ x₀, nativeCactusCondFn hl c T fs x₀ ∂(qLaw hl)`. -/
def nativeCactusVal {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) {k : ℕ}
    (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) : ℝ :=
  ∫ x₀ : ℝ, nativeCactusCondFn hl c T fs x₀ ∂(qLaw hl : Measure ℝ)

theorem nativeCactusVal_empty {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) (fs : Fin 0 → ℝ → ℝ) :
    nativeCactusVal hl c .empty fs = 1 := by
  haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := inferInstance
  simp [nativeCactusVal, nativeCactusCondFn]

/-- Continuity and uniform boundedness of `nativeCactusCondFn` on `[-a, a]`. -/
theorem nativeCactusCondFn_continuousOn {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ),
      (∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      ContinuousOn (nativeCactusCondFn hl c T fs) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
  | 0, .empty, fs, _ => by
      have heq : nativeCactusCondFn hl c .empty fs = fun _ => 1 := funext fun _ => by rw [nativeCactusCondFn]
      rw [heq]; exact continuousOn_const
  | k + 1, .node V h0 children, fs, hfs => by
    let a := bohrRawRadius lam
    let I := Set.Icc (-a) a
    let r := V.card
    have hr : 0 < r := Finset.card_pos.mpr ⟨_, h0⟩
    let μ' : Measure (Fin (r - 1) → ℝ) := Measure.pi fun _ : Fin (r - 1) => (qLaw hl : Measure ℝ)
    haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := inferInstance
    haveI : IsProbabilityMeasure μ' := inferInstance
    have hch_cont : ∀ s : Fin r,
        ContinuousOn (nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s))) I := by
      intro s
      have _hlt : gapLen V (finCycPrev s) < k + 1 := gapLen_lt V (finCycPrev s)
      exact nativeCactusCondFn_continuousOn hl hc_cont (children (finCycPrev s))
        (gapSubfun V fs (finCycPrev s)) (fun t => hfs _)
    let G : ℝ → (Fin (r - 1) → ℝ) → ℝ := fun x₀ ys =>
      let xs : Fin r → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
      c xs * ∏ s : Fin r,
        fs (outerIdx V s) (xs s) *
          nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)
    -- Joint continuity of `(x₀, ys) ↦ G x₀ ys` on `I × I^{r-1}`
    let K : Set (ℝ × (Fin (r - 1) → ℝ)) := I ×ˢ (Set.pi Set.univ fun _ : Fin (r - 1) => I)
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hxs_cont : Continuous (fun p : ℝ × (Fin (r - 1) → ℝ) =>
        (fun s : Fin r => if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩)) := by
      refine continuous_pi fun s => ?_
      by_cases hs : s.val = 0
      · simp only [hs, ↓reduceDIte]; exact continuous_fst
      · simp only [hs, ↓reduceDIte]; exact (continuous_apply _).comp continuous_snd
    have hG_joint : ContinuousOn (fun p : ℝ × (Fin (r - 1) → ℝ) => G p.1 p.2) K := by
      have hmaps : Set.MapsTo (fun p : ℝ × (Fin (r - 1) → ℝ) =>
          (fun s : Fin r => if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩)) K
          (Set.pi Set.univ fun _ : Fin r => I) := by
        intro p hp s _
        by_cases hs : s.val = 0
        · simp only [hs, ↓reduceDIte]; exact hp.1
        · simp only [hs, ↓reduceDIte]; exact hp.2 _ (Set.mem_univ _)
      refine ((hc_cont r).comp hxs_cont.continuousOn hmaps).mul
        (continuousOn_finset_prod Finset.univ fun s _ => ?_)
      have hcoord_cont : ContinuousOn (fun p : ℝ × (Fin (r - 1) → ℝ) =>
          if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩) K :=
        ((continuous_apply s).comp hxs_cont).continuousOn
      have hcoord_maps : Set.MapsTo (fun p : ℝ × (Fin (r - 1) → ℝ) =>
          if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩) K I :=
        fun p hp => hmaps hp s (Set.mem_univ _)
      exact ((hfs (outerIdx V s)).comp hcoord_cont hcoord_maps).mul
        ((hch_cont s).comp hcoord_cont hcoord_maps)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_joint
    -- Uniform continuity of `G` on the compact set `K` gives continuity of `x₀ ↦ ∫ G x₀ ys dμ'` directly!
    have huc := hK_comp.uniformContinuousOn_of_continuous hG_joint
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x₁ hx₁ hxdist => ?_⟩
    rw [nativeCactusCondFn, nativeCactusCondFn]
    change dist (∫ ys, G x₁ ys ∂μ') (∫ ys, G x₀ ys ∂μ') < ε
    rw [Real.dist_eq]
    have hint : ∀ x ∈ I, Integrable (G x) μ' := fun x hx =>
      qLaw_pi_integrable_of_continuousOn hl (hG_joint.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun ys hys => ⟨hx, hys⟩))
    rw [← integral_sub (hint x₁ hx₁) (hint x₀ hx₀)]
    have hae_lt : ∀ᵐ ys ∂μ', ‖G x₁ ys - G x₀ ys‖ ≤ ε / 2 := by
      filter_upwards [qLaw_pi_ae_mem_Icc hl (r - 1)] with ys hys
      have h1 : (x₁, ys) ∈ K := ⟨hx₁, fun i _ => hys i⟩
      have h0' : (x₀, ys) ∈ K := ⟨hx₀, fun i _ => hys i⟩
      have hd : dist (x₁, ys) (x₀, ys) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxdist
      have hlt := hδ_prop (x₁, ys) h1 (x₀, ys) h0' hd
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hlt.le
    calc |∫ ys, (G x₁ ys - G x₀ ys) ∂μ'|
        ≤ ∫ ys, ‖G x₁ ys - G x₀ ys‖ ∂μ' := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ys, (ε / 2) ∂μ' :=
          integral_mono_ae (hint x₁ hx₁ |>.sub (hint x₀ hx₀) |>.norm) (integrable_const _) hae_lt
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
termination_by k => k

/-- Continuity of `nativeBCumulantDensity hl` on `[-a, a]^r`. -/
theorem nativeBCumulantDensity_continuousOn {lam : ℝ} (hl : 0 < lam) (r : ℕ) :
    ContinuousOn (nativeBCumulantDensity hl (k := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  intro xs hxs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlip_nn : 0 ≤ nativeBCumulantLip lam r := by
    unfold nativeBCumulantLip
    have ha := (bohr_raw_radius_lt_wall hl).1
    have hB := (canonical_heat_pochhammer_range lam hl).1
    have hqC := (qHermiteConst_pos hl).le
    have hq_nn : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
    have hsum_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * (canonicalHeatQ lam) ^ n :=
      tsum_nonneg fun _ => by positivity
    positivity
  let L : ℝ := nativeBCumulantLip lam r + 1
  have hL : 0 < L := by linarith
  refine ⟨ε / (L * ((r : ℝ) + 1)), by positivity, fun ys hys hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := nativeBCumulantDensity_lipschitz hl (fun s => hys s (Set.mem_univ _)) (fun s => hxs s (Set.mem_univ _))
  have hsum_le : (∑ s : Fin r, |ys s - xs s|) ≤ (r : ℝ) * dist ys xs := by
    calc ∑ s : Fin r, |ys s - xs s|
        ≤ ∑ _s : Fin r, dist ys xs :=
          Finset.sum_le_sum fun s _ => by simpa [Real.dist_eq] using dist_le_pi_dist ys xs s
      _ = (r : ℝ) * dist ys xs := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc |nativeBCumulantDensity hl ys - nativeBCumulantDensity hl xs|
      ≤ nativeBCumulantLip lam r * ∑ s : Fin r, |ys s - xs s| := hlip
    _ ≤ L * ((r : ℝ) * dist ys xs) := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun s _ => abs_nonneg (ys s - xs s)]
    _ < L * (((r : ℝ) + 1) * (ε / (L * ((r : ℝ) + 1)))) := by
        have hnn : 0 ≤ dist ys xs := dist_nonneg
        have hpos2 : 0 < ε / (L * ((r : ℝ) + 1)) := by positivity
        exact mul_lt_mul_of_pos_left (by nlinarith) hL
    _ = ε := by field_simp

open Classical in
/-- `Fintype` instance on `RootedCactus k` from `allRootedCacti` and `allRootedCacti_complete`. -/
noncomputable instance instFintypeRootedCactus (k : ℕ) : Fintype (RootedCactus k) :=
  ⟨(allRootedCacti k).toFinset, fun T => List.mem_toFinset.mpr (allRootedCacti_complete T)⟩

/-- Splitting a `RootedCactus (k + 1)` into its root block `V ∋ 0` and child family `children`. -/
def rootedCactusNodeEquiv (k : ℕ) :
    RootedCactus (k + 1) ≃
      Σ (V : {V : Finset (Fin (k + 1)) // (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V}),
        (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)) where
  toFun
    | .node V h0 children => ⟨⟨V, h0⟩, children⟩
  invFun p := .node p.1.1 p.1.2 p.2
  left_inv
    | .node _ _ _ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Fubini identity for `nativeCactusVal` on a `node` cactus: integrating `x₀` against `qLaw`
recombines `(x₀, ys)` into `xs : Fin V.card → ℝ` against `Measure.pi (fun _ => qLaw)`! -/
theorem nativeCactusVal_node_eq_pi_integral {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {k : ℕ} (V : Finset (Fin (k + 1))) (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (children : ∀ t : Fin V.card, RootedCactus (gapLen V t))
    (fs : Fin (k + 1) → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    nativeCactusVal hl c (.node V h0 children) fs =
      ∫ xs : Fin V.card → ℝ,
        c xs *
          ∏ s : Fin V.card,
            fs (outerIdx V s) (xs s) *
              nativeCactusCondFn hl c (children (finCycPrev s))
                (gapSubfun V fs (finCycPrev s)) (xs s)
        ∂(Measure.pi fun _ : Fin V.card => (qLaw hl : Measure ℝ)) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let m := V.card - 1
  have hm : m + 1 = V.card := Nat.sub_add_cancel hr
  -- Transport `Measure.pi (fun _ : Fin V.card => μ)` along `finCongr hm.symm` to `Fin (m + 1) → ℝ`,
  -- then apply `measurePreserving_piFinSuccAbove` at `0` + `integral_prod`!
  let F : (Fin V.card → ℝ) → ℝ := fun xs =>
    c xs * ∏ s : Fin V.card,
      fs (outerIdx V s) (xs s) *
        nativeCactusCondFn hl c (children (finCycPrev s))
          (gapSubfun V fs (finCycPrev s)) (xs s)
  have hF_cont : ContinuousOn F
      (Set.pi Set.univ fun _ : Fin V.card => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine (hc_cont V.card).mul (continuousOn_finset_prod Finset.univ fun s _ => ?_)
    have hch := nativeCactusCondFn_continuousOn hl hc_cont (children (finCycPrev s))
      (gapSubfun V fs (finCycPrev s)) (fun t => hfs _)
    let Kpi : Set (Fin V.card → ℝ) := Set.pi Set.univ fun _ : Fin V.card => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hmaps : Set.MapsTo (fun xs : Fin V.card → ℝ => xs s) Kpi (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      fun xs hxs => hxs s (Set.mem_univ _)
    exact ((hfs (outerIdx V s)).comp (continuous_apply s).continuousOn hmaps).mul
      (hch.comp (continuous_apply s).continuousOn hmaps)
  have hF_int : Integrable F (Measure.pi fun _ : Fin V.card => μ) :=
    qLaw_pi_integrable_of_continuousOn hl hF_cont
  let e1 : (Fin (m + 1) → ℝ) ≃ᵐ (Fin V.card → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin V.card => ℝ) (finCongr hm)
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (m + 1) => μ) (Measure.pi fun _ : Fin V.card => μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin V.card => μ) (finCongr hm)
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin (m + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hcomp_eq : ∀ p : ℝ × (Fin m → ℝ),
      F (e1 (e2.symm p)) =
        F (fun s : Fin V.card => if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩) := by
    intro ⟨x₀, ys⟩
    congr 1; funext s
    have h1 : e1 (e2.symm (x₀, ys)) s = (e2.symm (x₀, ys)) (s.cast hm.symm) := by
      have ht : s = (finCongr hm) (s.cast hm.symm) := by ext; simp
      conv_lhs => rw [ht]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin V.card => ℝ) (finCongr hm) (e2.symm (x₀, ys)) (s.cast hm.symm)
    rw [h1]
    change Fin.insertNth (α := fun _ => ℝ) 0 x₀ ys (s.cast hm.symm) = _
    by_cases hs : s.val = 0
    · rw [dif_pos hs]
      have hz : s.cast hm.symm = 0 := Fin.ext hs
      rw [hz, Fin.insertNth_apply_same]
    · rw [dif_neg hs]
      have hsucc : s.cast hm.symm = Fin.succ ⟨s.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc, show (⟨s.val - 1, by omega⟩ : Fin m).succ = (0 : Fin (m + 1)).succAbove ⟨s.val - 1, by omega⟩ from rfl,
        Fin.insertNth_apply_succAbove]
  have hInt1 : (∫ xs, F xs ∂(Measure.pi fun _ : Fin V.card => μ)) =
      ∫ xs, F (e1 xs) ∂(Measure.pi fun _ : Fin (m + 1) => μ) :=
    (hmp1.integral_comp' F).symm
  have hInt2 : (∫ xs, F (e1 xs) ∂(Measure.pi fun _ : Fin (m + 1) => μ)) =
      ∫ p, F (e1 (e2.symm p)) ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    have h := hmp2.integral_comp' (fun p => F (e1 (e2.symm p)))
    simpa [e2.symm_apply_apply] using h
  have hInt_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => F (e1 (e2.symm p)))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    rw [← hmp2.integrable_comp_emb e2.measurableEmbedding]
    have h1 : (fun p : ℝ × (Fin m → ℝ) => F (e1 (e2.symm p))) ∘ e2 = fun xs => F (e1 xs) := by
      funext xs; simp
    rw [h1]
    exact (hmp1.integrable_comp_emb e1.measurableEmbedding).mpr hF_int
  change nativeCactusVal hl c (.node V h0 children) fs = ∫ xs, F xs ∂(Measure.pi fun _ : Fin V.card => μ)
  rw [hInt1, hInt2, MeasureTheory.integral_prod _ hInt_prod]
  unfold nativeCactusVal
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
  rw [nativeCactusCondFn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ys => ?_)
  exact (hcomp_eq (x₀, ys)).symm

/-- Multiplying slot `0` of `fs` by `h : ℝ → ℝ` simply multiplies `nativeCactusCondFn hl c T fs x₀`
by `h x₀` (because `0 ∈ V` always has `outerIdx V 0 = 0`, pinned to `x₀`!). -/
theorem nativeCactusCondFn_mul_slot0 {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) {k : ℕ}
    (T : RootedCactus (k + 1)) (fs : Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) (x₀ : ℝ) :
    nativeCactusCondFn hl c T (fun i x => if i = 0 then h x * fs 0 x else fs i x) x₀ =
      h x₀ * nativeCactusCondFn hl c T fs x₀ := by
  cases T with
  | node V h0 children =>
    rw [nativeCactusCondFn, nativeCactusCondFn, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ys => ?_)
    have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let s0 : Fin V.card := ⟨0, hr⟩
    have hs0_outer : outerIdx V s0 = 0 := outerIdx_zero_eq_zero V h0
    let fs' : Fin (k + 1) → ℝ → ℝ := fun i x => if i = 0 then h x * fs 0 x else fs i x
    -- On every gap `t`, `gapSubfun V fs' t = gapSubfun V fs t` because every gap index is `≥ gapStart V t + 1 ≥ 1 > 0`!
    have hgap_eq : ∀ t : Fin V.card, gapSubfun V fs' t = gapSubfun V fs t := by
      intro t; funext u
      have hpos : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ 0 := by
        intro heq; have := congrArg Fin.val heq; simp at this
      simp only [gapSubfun, fs', if_neg hpos]
    -- On `s : Fin V.card`: for `s = s0`, `outerIdx V s0 = 0` and `xs s0 = x₀`; for `s ≠ s0`, `outerIdx V s ≠ 0`!
    have hprod_eq :
        (∏ s : Fin V.card,
          fs' (outerIdx V s) (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) *
            nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs' (finCycPrev s))
              (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) =
        h x₀ * ∏ s : Fin V.card,
          fs (outerIdx V s) (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) *
            nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s))
              (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
      have h0fac : fs' (outerIdx V s0) (if hs : s0.val = 0 then x₀ else ys ⟨s0.val - 1, by omega⟩) *
          nativeCactusCondFn hl c (children (finCycPrev s0)) (gapSubfun V fs' (finCycPrev s0))
            (if hs : s0.val = 0 then x₀ else ys ⟨s0.val - 1, by omega⟩) =
          h x₀ * (fs (outerIdx V s0) (if hs : s0.val = 0 then x₀ else ys ⟨s0.val - 1, by omega⟩) *
            nativeCactusCondFn hl c (children (finCycPrev s0)) (gapSubfun V fs (finCycPrev s0))
              (if hs : s0.val = 0 then x₀ else ys ⟨s0.val - 1, by omega⟩)) := by
        simp only [s0, ↓reduceDIte, hs0_outer, fs', ↓reduceIte, hgap_eq]
        ring
      have hrest : (∏ s ∈ Finset.univ.erase s0,
          fs' (outerIdx V s) (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) *
            nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs' (finCycPrev s))
              (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) =
          ∏ s ∈ Finset.univ.erase s0,
            fs (outerIdx V s) (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) *
              nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s))
                (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : outerIdx V s ≠ 0 := by
          intro h0s
          have := (outerIdx_strictMono V).injective (h0s.trans hs0_outer.symm)
          exact (Finset.mem_erase.mp hs).1 this
        simp only [fs', if_neg hne, hgap_eq]
      rw [h0fac, hrest, mul_assoc]
    dsimp only
    rw [hprod_eq]; ring

/-- Multilinearity of `nativeCactusCondFn` (additivity and scalar multiplication in a single slot `i₀`). -/
theorem nativeCactusCondFn_update_add {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (g₁ g₂ : ℝ → ℝ),
      (∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      ContinuousOn g₁ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      ContinuousOn g₂ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      nativeCactusCondFn hl c T (Function.update fs i₀ (fun x => g₁ x + g₂ x)) x₀ =
        nativeCactusCondFn hl c T (Function.update fs i₀ g₁) x₀ +
        nativeCactusCondFn hl c T (Function.update fs i₀ g₂) x₀
  | 0, .empty, _, i₀, _, _, _, _, _, _, _ => Fin.elim0 i₀
  | k + 1, .node V h0 children, fs, i₀, g₁, g₂, hfs, hg1, hg2, x₀, hx₀ => by
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ : Fin (V.card - 1) => (qLaw hl : Measure ℝ)
    let f12 := Function.update fs i₀ (fun x => g₁ x + g₂ x)
    let f1 := Function.update fs i₀ g₁
    let f2 := Function.update fs i₀ g₂
    have hf1_c : ∀ i, ContinuousOn (f1 i) I := fun i => by
      by_cases h : i = i₀
      · subst h; simp only [f1, Function.update_self]; exact hg1
      · simp only [f1, Function.update_of_ne h]; exact hfs i
    have hf2_c : ∀ i, ContinuousOn (f2 i) I := fun i => by
      by_cases h : i = i₀
      · subst h; simp only [f2, Function.update_self]; exact hg2
      · simp only [f2, Function.update_of_ne h]; exact hfs i
    have hint_node : ∀ (f' : Fin (k + 1) → ℝ → ℝ), (∀ i, ContinuousOn (f' i) I) →
        Integrable (fun ys : Fin (V.card - 1) → ℝ =>
          let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
          c xs * ∏ s : Fin V.card,
            f' (outerIdx V s) (xs s) *
              nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s)) (xs s)) μ' := by
      intro f' hf'
      refine qLaw_pi_integrable_of_continuousOn hl ?_
      have hxs_c : Continuous (fun ys : Fin (V.card - 1) → ℝ =>
          (fun s : Fin V.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) := by
        refine continuous_pi fun s => ?_
        by_cases hs : s.val = 0
        · simp only [hs, ↓reduceDIte]; exact continuous_const
        · simp only [hs, ↓reduceDIte]; exact continuous_apply _
      have hmaps : Set.MapsTo (fun ys : Fin (V.card - 1) → ℝ =>
          (fun s : Fin V.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩))
          (Set.pi Set.univ fun _ : Fin (V.card - 1) => I) (Set.pi Set.univ fun _ : Fin V.card => I) := by
        intro ys hys s _
        by_cases hs : s.val = 0
        · simp only [hs, ↓reduceDIte]; exact hx₀
        · simp only [hs, ↓reduceDIte]; exact hys _ (Set.mem_univ _)
      refine ((hc_cont V.card).comp hxs_c.continuousOn hmaps).mul
        (continuousOn_finset_prod Finset.univ fun s _ => ?_)
      have hch := nativeCactusCondFn_continuousOn hl hc_cont (children (finCycPrev s))
        (gapSubfun V f' (finCycPrev s)) (fun t => hf' _)
      have hcc : ContinuousOn (fun ys : Fin (V.card - 1) → ℝ =>
          if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)
          (Set.pi Set.univ fun _ : Fin (V.card - 1) => I) :=
        ((continuous_apply s).comp hxs_c).continuousOn
      have hcm : Set.MapsTo (fun ys : Fin (V.card - 1) → ℝ =>
          if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)
          (Set.pi Set.univ fun _ : Fin (V.card - 1) => I) I := fun ys hys => hmaps hys s (Set.mem_univ _)
      exact ((hf' (outerIdx V s)).comp hcc hcm).mul (hch.comp hcc hcm)
    rw [nativeCactusCondFn, nativeCactusCondFn, nativeCactusCondFn, ← integral_add (hint_node f1 hf1_c) (hint_node f2 hf2_c)]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl (V.card - 1)] with ys hys
    let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
    have hxs_I : ∀ s : Fin V.card, xs s ∈ I := fun s => by
      dsimp only [xs]; split_ifs
      · exact hx₀
      · exact hys _
    by_cases hiV : i₀ ∈ V
    · -- `i₀ = outerIdx V s₀` for a unique `s₀`, and `i₀` appears in NO gap subword!
      obtain ⟨s₀, hs₀⟩ := exists_outerIdx_of_mem V hiV
      have hgap_eq : ∀ (f' : Fin (k + 1) → ℝ → ℝ), (∀ j, j ≠ i₀ → f' j = fs j) →
          ∀ t : Fin V.card, gapSubfun V f' t = gapSubfun V fs t := by
        intro f' hne t; funext u
        have hne_idx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
          intro hEq
          have hu_notV : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ∉ V := by
            intro hmem
            obtain ⟨s', hs'⟩ := exists_outerIdx_of_mem V hmem
            have hlt1 : gapStart V t < (outerIdx V s').val := by rw [hs']; simp; omega
            have hgt_s : t < s' := (outerIdx_strictMono V).lt_iff_lt.mp hlt1
            have hle_next : t.val + 1 ≤ s'.val := hgt_s
            have hge2 : gapEnd V t ≤ (outerIdx V s').val := by
              unfold gapEnd
              rw [dif_pos (by have := s'.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := s'.isLt; omega⟩ : Fin V.card) ≤ s' from hle_next)
            have hu_lt := u.isLt; unfold gapLen at hu_lt
            have : (outerIdx V s').val = gapStart V t + 1 + u.val := congrArg Fin.val hs'
            omega
          exact hu_notV (hEq ▸ hiV)
        exact hne _ hne_idx
      have hfac_eq : ∀ s : Fin V.card, s ≠ s₀ →
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
          f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) ∧
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
          f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) := by
        intro s hs
        have hne : outerIdx V s ≠ i₀ := fun h => hs ((outerIdx_strictMono V).injective (h.trans hs₀.symm))
        simp only [f12, f1, f2, Function.update_of_ne hne,
          hgap_eq f12 (fun _ h => Function.update_of_ne h _ _),
          hgap_eq f1 (fun _ h => Function.update_of_ne h _ _),
          hgap_eq f2 (fun _ h => Function.update_of_ne h _ _), and_self]
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest1 : (∏ s ∈ Finset.univ.erase s₀,
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) :=
        Finset.prod_congr rfl fun s hs => (hfac_eq s (Finset.mem_erase.mp hs).1).1
      have hrest2 : (∏ s ∈ Finset.univ.erase s₀,
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) :=
        Finset.prod_congr rfl fun s hs => (hfac_eq s (Finset.mem_erase.mp hs).1).2
      rw [← hrest1, ← hrest2]
      have h012 : f12 (outerIdx V s₀) (xs s₀) = g₁ (xs s₀) + g₂ (xs s₀) := by rw [hs₀]; simp [f12]
      have h01 : f1 (outerIdx V s₀) (xs s₀) = g₁ (xs s₀) := by rw [hs₀]; simp [f1]
      have h02 : f2 (outerIdx V s₀) (xs s₀) = g₂ (xs s₀) := by rw [hs₀]; simp [f2]
      change c xs * (f12 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        c xs * (f1 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) +
        c xs * (f2 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s))
      rw [h012, h01, h02,
        hgap_eq f12 (fun _ h => Function.update_of_ne h _ _),
        hgap_eq f1 (fun _ h => Function.update_of_ne h _ _),
        hgap_eq f2 (fun _ h => Function.update_of_ne h _ _)]
      ring
    · -- `i₀ ∉ V`: `i₀` lies in a unique gap `t₀`, so let `s₀ = finCycNext t₀` (`finCycPrev s₀ = t₀`) and apply IH to child `t₀`!
      obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_gap_of_not_mem V h0 hiV
      have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let s₀ : Fin V.card := finCycNext t₀
      have hprev_s₀ : finCycPrev s₀ = t₀ := finCycPrev_finCycNext t₀
      let u₀ : Fin (gapLen V t₀) := ⟨i₀.val - gapStart V t₀ - 1, by unfold gapLen; omega⟩
      have houter_ne : ∀ s : Fin V.card, outerIdx V s ≠ i₀ := fun s h => hiV (h ▸ outerIdx_mem V s)
      have hgap_t₀ : ∀ (g' : ℝ → ℝ),
          gapSubfun V (Function.update fs i₀ g') t₀ = Function.update (gapSubfun V fs t₀) u₀ g' := by
        intro g'; funext u
        by_cases hu : u = u₀
        · subst hu
          unfold gapSubfun
          rw [show (⟨gapStart V t₀ + 1 + u₀.val, by have := gapEnd_le V t₀; have := u₀.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) = i₀ from
              Fin.ext (by dsimp only [u₀]; omega),
            Function.update_self, Function.update_self]
        · have hidx : (⟨gapStart V t₀ + 1 + u.val, by have := gapEnd_le V t₀; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro hEq; apply hu; apply Fin.ext
            have hval : gapStart V t₀ + 1 + u.val = i₀.val := congrArg Fin.val hEq
            change u.val = i₀.val - gapStart V t₀ - 1
            omega
          unfold gapSubfun
          rw [Function.update_of_ne hidx, Function.update_of_ne hu]
      have hgap_other : ∀ (g' : ℝ → ℝ) (t : Fin V.card), t ≠ t₀ →
          gapSubfun V (Function.update fs i₀ g') t = gapSubfun V fs t := by
        intro g' t ht; funext u
        have hidx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
          intro hEq
          have hv : gapStart V t + 1 + u.val = i₀.val := congrArg Fin.val hEq
          have hu_lt : u.val < gapLen V t := u.isLt
          have h1 : gapStart V t < i₀.val := by omega
          have h2 : i₀.val < gapEnd V t := by unfold gapLen at hu_lt; omega
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · have hge : gapEnd V t ≤ gapStart V t₀ := by
              unfold gapEnd; rw [dif_pos (by have := t₀.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := t₀.isLt; omega⟩ : Fin V.card) ≤ t₀ from hlt)
            omega
          · have hge : gapEnd V t₀ ≤ gapStart V t := by
              unfold gapEnd; rw [dif_pos (by have := t.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t₀.val + 1, by have := t.isLt; omega⟩ : Fin V.card) ≤ t from hgt)
            omega
        simp only [gapSubfun, Function.update_of_ne hidx]
      have hfac_other : ∀ s : Fin V.card, s ≠ s₀ →
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
          f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) ∧
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
          f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) := by
        intro s hs
        have hprev_ne : finCycPrev s ≠ t₀ := fun h =>
          hs (by rw [← finCycNext_finCycPrev s, h])
        simp only [f12, f1, f2, Function.update_of_ne (houter_ne s),
          hgap_other _ _ hprev_ne, and_self]
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest1 : (∏ s ∈ Finset.univ.erase s₀,
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) :=
        Finset.prod_congr rfl fun s hs => (hfac_other s (Finset.mem_erase.mp hs).1).1
      have hrest2 : (∏ s ∈ Finset.univ.erase s₀,
          f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) :=
        Finset.prod_congr rfl fun s hs => (hfac_other s (Finset.mem_erase.mp hs).1).2
      rw [← hrest1, ← hrest2]
      have hih : nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) =
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) +
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) := by
        have _hlt : gapLen V t₀ < k + 1 := gapLen_lt V t₀
        rw [hprev_s₀, hgap_t₀, hgap_t₀, hgap_t₀]
        exact nativeCactusCondFn_update_add hl hc_cont (children t₀) (gapSubfun V fs t₀) u₀ g₁ g₂
          (fun _ => hfs _) hg1 hg2 (xs s₀) (hxs_I s₀)
      have hfs0 : f12 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) ∧
          f1 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) ∧
          f2 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) := by
        simp [f12, f1, f2, Function.update_of_ne (houter_ne s₀)]
      change c xs * (f12 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
        c xs * (f1 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) +
        c xs * (f2 (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s))
      rw [hfs0.1, hfs0.2.1, hfs0.2.2, hih]; ring
termination_by k => k

theorem nativeCactusCondFn_update_smul {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ} :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (α : ℝ) (g : ℝ → ℝ) (x₀ : ℝ),
      nativeCactusCondFn hl c T (Function.update fs i₀ (fun x => α * g x)) x₀ =
        α * nativeCactusCondFn hl c T (Function.update fs i₀ g) x₀
  | 0, .empty, _, i₀, _, _, _ => Fin.elim0 i₀
  | k + 1, .node V h0 children, fs, i₀, α, g, x₀ => by
    let fA := Function.update fs i₀ (fun x => α * g x)
    let fB := Function.update fs i₀ g
    rw [nativeCactusCondFn, nativeCactusCondFn, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ys => ?_)
    let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
    by_cases hiV : i₀ ∈ V
    · obtain ⟨s₀, hs₀⟩ := exists_outerIdx_of_mem V hiV
      have hgap_eq : ∀ (f' : Fin (k + 1) → ℝ → ℝ), (∀ j, j ≠ i₀ → f' j = fs j) →
          ∀ t : Fin V.card, gapSubfun V f' t = gapSubfun V fs t := by
        intro f' hne t; funext u
        have hne_idx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
          intro hEq
          have hu_notV : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ∉ V := by
            intro hmem
            obtain ⟨s', hs'⟩ := exists_outerIdx_of_mem V hmem
            have hlt1 : gapStart V t < (outerIdx V s').val := by rw [hs']; simp; omega
            have hgt_s : t < s' := (outerIdx_strictMono V).lt_iff_lt.mp hlt1
            have hge2 : gapEnd V t ≤ (outerIdx V s').val := by
              unfold gapEnd; rw [dif_pos (by have := s'.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := s'.isLt; omega⟩ : Fin V.card) ≤ s' from hgt_s)
            have hu_lt := u.isLt; unfold gapLen at hu_lt
            have : (outerIdx V s').val = gapStart V t + 1 + u.val := congrArg Fin.val hs'
            omega
          exact hu_notV (hEq ▸ hiV)
        exact hne _ hne_idx
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest : (∏ s ∈ Finset.univ.erase s₀,
          fA (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fA (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          fB (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fB (finCycPrev s)) (xs s) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : outerIdx V s ≠ i₀ := fun h => (Finset.mem_erase.mp hs).1 ((outerIdx_strictMono V).injective (h.trans hs₀.symm))
        simp only [fA, fB, Function.update_of_ne hne,
          hgap_eq fA (fun _ h => Function.update_of_ne h _ _),
          hgap_eq fB (fun _ h => Function.update_of_ne h _ _)]
      rw [hrest, hs₀]
      simp only [fA, fB, Function.update_self,
        hgap_eq fA (fun _ h => Function.update_of_ne h _ _),
        hgap_eq fB (fun _ h => Function.update_of_ne h _ _)]
      ring
    · obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_gap_of_not_mem V h0 hiV
      have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let s₀ : Fin V.card := finCycNext t₀
      have hprev_s₀ : finCycPrev s₀ = t₀ := finCycPrev_finCycNext t₀
      let u₀ : Fin (gapLen V t₀) := ⟨i₀.val - gapStart V t₀ - 1, by unfold gapLen; omega⟩
      have houter_ne : ∀ s : Fin V.card, outerIdx V s ≠ i₀ := fun s h => hiV (h ▸ outerIdx_mem V s)
      have hgap_t₀ : ∀ (g' : ℝ → ℝ),
          gapSubfun V (Function.update fs i₀ g') t₀ = Function.update (gapSubfun V fs t₀) u₀ g' := by
        intro g'; funext u
        by_cases hu : u = u₀
        · subst hu
          unfold gapSubfun
          rw [show (⟨gapStart V t₀ + 1 + u₀.val, by have := gapEnd_le V t₀; have := u₀.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) = i₀ from
              Fin.ext (by dsimp only [u₀]; omega),
            Function.update_self, Function.update_self]
        · have hidx : (⟨gapStart V t₀ + 1 + u.val, by have := gapEnd_le V t₀; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro hEq; apply hu; apply Fin.ext
            have hval : gapStart V t₀ + 1 + u.val = i₀.val := congrArg Fin.val hEq
            change u.val = i₀.val - gapStart V t₀ - 1
            omega
          unfold gapSubfun
          rw [Function.update_of_ne hidx, Function.update_of_ne hu]
      have hgap_other : ∀ (g' : ℝ → ℝ) (t : Fin V.card), t ≠ t₀ →
          gapSubfun V (Function.update fs i₀ g') t = gapSubfun V fs t := by
        intro g' t ht; funext u
        have hidx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
          intro hEq
          have hv : gapStart V t + 1 + u.val = i₀.val := congrArg Fin.val hEq
          have hu_lt : u.val < gapLen V t := u.isLt
          have h1 : gapStart V t < i₀.val := by omega
          have h2 : i₀.val < gapEnd V t := by unfold gapLen at hu_lt; omega
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · have hge : gapEnd V t ≤ gapStart V t₀ := by
              unfold gapEnd; rw [dif_pos (by have := t₀.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := t₀.isLt; omega⟩ : Fin V.card) ≤ t₀ from hlt)
            omega
          · have hge : gapEnd V t₀ ≤ gapStart V t := by
              unfold gapEnd; rw [dif_pos (by have := t.isLt; omega)]
              exact (outerIdx_strictMono V).monotone (show (⟨t₀.val + 1, by have := t.isLt; omega⟩ : Fin V.card) ≤ t from hgt)
            omega
        simp only [gapSubfun, Function.update_of_ne hidx]
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest : (∏ s ∈ Finset.univ.erase s₀,
          fA (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fA (finCycPrev s)) (xs s)) =
        ∏ s ∈ Finset.univ.erase s₀,
          fB (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fB (finCycPrev s)) (xs s) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hprev_ne : finCycPrev s ≠ t₀ := fun h =>
          (Finset.mem_erase.mp hs).1 (by rw [← finCycNext_finCycPrev s, h])
        simp only [fA, fB, Function.update_of_ne (houter_ne s), hgap_other _ _ hprev_ne]
      rw [hrest]
      have hih : nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V fA (finCycPrev s₀)) (xs s₀) =
          α * nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V fB (finCycPrev s₀)) (xs s₀) := by
        have _hlt : gapLen V t₀ < k + 1 := gapLen_lt V t₀
        rw [hprev_s₀, hgap_t₀, hgap_t₀]
        exact nativeCactusCondFn_update_smul hl (children t₀) (gapSubfun V fs t₀) u₀ α g (xs s₀)
      change c xs * (fA (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V fA (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            fB (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fB (finCycPrev s)) (xs s)) =
        α * (c xs * (fB (outerIdx V s₀) (xs s₀) *
          nativeCactusCondFn hl c (children (finCycPrev s₀)) (gapSubfun V fB (finCycPrev s₀)) (xs s₀) *
          ∏ s ∈ Finset.univ.erase s₀,
            fB (outerIdx V s) (xs s) * nativeCactusCondFn hl c (children (finCycPrev s)) (gapSubfun V fB (finCycPrev s)) (xs s)))
      simp only [fA, fB, Function.update_of_ne (houter_ne s₀), hih]; ring
termination_by k => k

theorem nativeCactusVal_update_add {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (g₁ g₂ : ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg1 : ContinuousOn g₁ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hg2 : ContinuousOn g₂ (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    nativeCactusVal hl c T (Function.update fs i₀ (fun x => g₁ x + g₂ x)) =
      nativeCactusVal hl c T (Function.update fs i₀ g₁) +
      nativeCactusVal hl c T (Function.update fs i₀ g₂) := by
  unfold nativeCactusVal
  have hint1 : Integrable (nativeCactusCondFn hl c T (Function.update fs i₀ g₁)) (qLaw hl : Measure ℝ) :=
    qLaw_integrable_of_continuousOn hl (nativeCactusCondFn_continuousOn hl hc_cont T _ fun i => by
      by_cases h : i = i₀
      · subst h; simp [hg1]
      · simp [h, hfs i])
  have hint2 : Integrable (nativeCactusCondFn hl c T (Function.update fs i₀ g₂)) (qLaw hl : Measure ℝ) :=
    qLaw_integrable_of_continuousOn hl (nativeCactusCondFn_continuousOn hl hc_cont T _ fun i => by
      by_cases h : i = i₀
      · subst h; simp [hg2]
      · simp [h, hfs i])
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  exact nativeCactusCondFn_update_add hl hc_cont T fs i₀ g₁ g₂ hfs hg1 hg2 x₀ hx₀

theorem nativeCactusVal_update_smul {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) {k : ℕ} (T : RootedCactus k)
    (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (α : ℝ) (g : ℝ → ℝ) :
    nativeCactusVal hl c T (Function.update fs i₀ (fun x => α * g x)) =
      α * nativeCactusVal hl c T (Function.update fs i₀ g) := by
  unfold nativeCactusVal
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
  exact nativeCactusCondFn_update_smul hl T fs i₀ α g x₀

/-- Helper: single-slot multilinearity lifting the cactus trace identity across a finite `Polynomial ℝ` linear combination. -/
private theorem native_cactus_poly_slot_linear_step {lam : ℝ} (hl : 0 < lam) {m : ℕ}
    (ps : Fin (m + 1) → Polynomial ℝ) (i₀ : Fin (m + 1))
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (qs : ι → Polynomial ℝ)
    (hu : ∀ u ∈ s, synchronizedTrace (nativeQ (canonicalHeatQ lam))
        ((List.ofFn fun i : Fin (m + 1) =>
          evalPolyA (c := 2) (Function.update ps i₀ (qs u) i) * genB2S).prod) =
      ∑ T : RootedCactus (m + 1),
        nativeCactusVal hl (nativeBCumulantDensity hl) T
          (fun i x => (Function.update ps i₀ (qs u) i).eval x)) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
        ((List.ofFn fun i : Fin (m + 1) =>
          evalPolyA (c := 2) (Function.update ps i₀ (∑ u ∈ s, Polynomial.C (a u) * qs u) i) * genB2S).prod) =
      ∑ T : RootedCactus (m + 1),
        nativeCactusVal hl (nativeBCumulantDensity hl) T
          (fun i x => (Function.update ps i₀ (∑ u ∈ s, Polynomial.C (a u) * qs u) i).eval x) := by
  let q := canonicalHeatQ lam
  let pre : SynchronizedAlgebra 2 :=
    (List.ofFn fun t : Fin i₀.val => evalPolyA (c := 2) (ps ⟨t.val, lt_trans t.isLt i₀.isLt⟩) * genB2S).prod
  let post : SynchronizedAlgebra 2 :=
    (List.ofFn fun t : Fin (m - i₀.val) => evalPolyA (c := 2) (ps ⟨i₀.val + 1 + t.val, by omega⟩) * genB2S).prod
  have hsplit_alg : ∀ Q : Polynomial ℝ,
      (List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (Function.update ps i₀ Q i) * genB2S).prod =
        pre * (evalPolyA (c := 2) Q * genB2S) * post := by
    intro Q
    have hlist : (List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (Function.update ps i₀ Q i) * genB2S) =
        ((List.ofFn fun t : Fin i₀.val => evalPolyA (c := 2) (ps ⟨t.val, lt_trans t.isLt i₀.isLt⟩) * genB2S) ++
          [evalPolyA (c := 2) Q * genB2S]) ++
        (List.ofFn fun t : Fin (m - i₀.val) => evalPolyA (c := 2) (ps ⟨i₀.val + 1 + t.val, by omega⟩) * genB2S) := by
      refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
        List.length_singleton]
      split_ifs with h1 h2
      · have hne : (⟨idx, hi1⟩ : Fin (m + 1)) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [Function.update_of_ne hne]
      · have hfin : ∀ h, (⟨idx, h⟩ : Fin (m + 1)) = i₀ := fun h => Fin.ext (by dsimp only; omega)
        rw [List.getElem_singleton]
        congr 1; exact congrArg (evalPolyA (c := 2)) ((congrArg (Function.update ps i₀ Q) (hfin _)).trans (Function.update_self i₀ Q ps))
      · have hne : (⟨idx, hi1⟩ : Fin (m + 1)) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Function.update_of_ne hne]
        congr 3; apply Fin.ext; dsimp only; omega
    rw [hlist, List.prod_append, List.prod_append, List.prod_singleton]
  rw [hsplit_alg]
  have hL_lin : synchronizedTrace (nativeQ q)
        (pre * (evalPolyA (c := 2) (∑ u ∈ s, Polynomial.C (a u) * qs u) * genB2S) * post) =
      ∑ u ∈ s, a u * synchronizedTrace (nativeQ q)
        (pre * (evalPolyA (c := 2) (qs u) * genB2S) * post) := by
    have hsum_alg : pre * (evalPolyA (c := 2) (∑ u ∈ s, Polynomial.C (a u) * qs u) * genB2S) * post =
        ∑ u ∈ s, a u • (pre * (evalPolyA (c := 2) (qs u) * genB2S) * post) := by
      simp only [evalPolyA, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    rw [hsum_alg, map_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  rw [hL_lin]
  have hR_lin : ∀ T : RootedCactus (m + 1),
      nativeCactusVal hl (nativeBCumulantDensity hl) T
        (fun i x => (Function.update ps i₀ (∑ u ∈ s, Polynomial.C (a u) * qs u) i).eval x) =
      ∑ u ∈ s, a u * nativeCactusVal hl (nativeBCumulantDensity hl) T
        (fun i x => (Function.update ps i₀ (qs u) i).eval x) := by
    intro T
    let fs0 : Fin (m + 1) → ℝ → ℝ := fun i x => (ps i).eval x
    have hupd_eval : ∀ Q : Polynomial ℝ,
        (fun i x => (Function.update ps i₀ Q i).eval x) = Function.update fs0 i₀ (fun x => Q.eval x) := by
      intro Q; funext i x
      by_cases h : i = i₀
      · subst h; simp [fs0]
      · simp [fs0, h]
    rw [hupd_eval]
    clear hu hL_lin
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Polynomial.eval_zero]
      have h0 : (fun _ : ℝ => (0 : ℝ)) = fun x => 0 * (0 : ℝ) := by funext _; ring
      rw [h0, nativeCactusVal_update_smul, zero_mul]
    | insert u t hut iht =>
      rw [Finset.sum_insert hut, Finset.sum_insert hut]
      have hev : (fun x => (Polynomial.C (a u) * qs u + ∑ v ∈ t, Polynomial.C (a v) * qs v).eval x) =
          fun x => (Polynomial.C (a u) * qs u).eval x + (∑ v ∈ t, Polynomial.C (a v) * qs v).eval x := by
        funext x; exact Polynomial.eval_add
      rw [hev, nativeCactusVal_update_add hl (nativeBCumulantDensity_continuousOn hl) T fs0 i₀ _ _
        (fun _ => (Polynomial.continuous _).continuousOn)
        (Polynomial.continuous _).continuousOn (Polynomial.continuous _).continuousOn, iht]
      congr 1
      have hsm : (fun x => (Polynomial.C (a u) * qs u).eval x) = fun x => a u * (qs u).eval x := by
        funext x; simp
      rw [hsm, nativeCactusVal_update_smul, ← hupd_eval]
  simp_rw [hR_lin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu' => ?_
  rw [← Finset.mul_sum, ← hsplit_alg, hu u hu']

/-- **Main strong-induction theorem:** for EVERY `k : ℕ`, BOTH:
1. `(condExpPoly q (abWord ns)).eval =ᵐ[qLaw hl] fun x₀ => ∑ T : RootedCactus k, nativeCactusCondFn hl c^B T (H_{ns}) x₀`, and
2. for EVERY `ps : Fin k → Polynomial ℝ`,
   `synchronizedTrace (nativeQ q) ((List.ofFn fun i => evalPolyA (ps i) * genB2S).prod) = ∑ T : RootedCactus k, nativeCactusVal hl c^B T (eval ps)`. -/
theorem native_cactus_joint_induction {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    (∀ ns : Fin k → ℕ,
      (fun x₀ => (condExpPoly (canonicalHeatQ lam) (abWord ns)).eval x₀) =ᵐ[(qLaw hl : Measure ℝ)]
        (fun x₀ => ∑ T : RootedCactus k,
          nativeCactusCondFn hl (nativeBCumulantDensity hl) T
            (fun i x => (qHermitePoly (canonicalHeatQ lam) (ns i)).eval x) x₀)) ∧
    (∀ ps : Fin k → Polynomial ℝ,
      synchronizedTrace (nativeQ (canonicalHeatQ lam))
          ((List.ofFn fun i : Fin k => evalPolyA (c := 2) (ps i) * genB2S).prod) =
        ∑ T : RootedCactus k,
          nativeCactusVal hl (nativeBCumulantDensity hl) T (fun i x => (ps i).eval x)) := by
  let q := canonicalHeatQ lam
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨fun ns => ?_, fun ps => ?_⟩
      · have hab0 : abWord ns = [] := by simp [abWord]
        have hce0 : condExpPoly q [] = 1 := by
          unfold condExpPoly
          have hm0 : mixedLen [] = 0 := rfl
          rw [hm0, Finset.sum_range_one]
          have hol0 : openLegWeight q [] 0 = 1 := by
            have h := qFact_mul_openLegWeight_eq_trace q [] (le_rfl : 0 ≤ mixedLen [])
            simp only [qFact, one_mul, qHermiteAlg, mixedAlg, List.map_nil, List.prod_nil, mul_one] at h
            rw [h]; exact synchronized_trace_one (nativeQ q)
          rw [hol0, one_smul]; rfl
        rw [hab0, hce0]
        filter_upwards with x₀
        have huniv0 : (Finset.univ : Finset (RootedCactus 0)) = {.empty} := by
          ext T; cases T; simp
        rw [huniv0, Finset.sum_singleton]
        simp [nativeCactusCondFn]
      · have huniv0 : (Finset.univ : Finset (RootedCactus 0)) = {.empty} := by
          ext T; cases T; simp
        rw [huniv0, Finset.sum_singleton, nativeCactusVal_empty]
        simp [synchronized_trace_one]
    | succ m =>
      -- Part A: Prove the trace identity for `q`-Hermite words `abWord ns` using `synchronizedTrace_abWord_outerBlock_decomp` + IH!
      have htrace_H : ∀ ns : Fin (m + 1) → ℕ,
          synchronizedTrace (nativeQ q) (mixedAlg q (abWord ns)) =
            ∑ T : RootedCactus (m + 1),
              nativeCactusVal hl (nativeBCumulantDensity hl) T
                (fun i x => (qHermitePoly q (ns i)).eval x) := by
        intro ns
        let fs : Fin (m + 1) → ℝ → ℝ := fun i x => (qHermitePoly q (ns i)).eval x
        rw [synchronizedTrace_abWord_outerBlock_decomp hl ns]
        -- Rewrite the RHS sum over `T : RootedCactus (m + 1)` via `rootedCactusNodeEquiv m`!
        rw [Fintype.sum_equiv (rootedCactusNodeEquiv m) _
          (fun p => nativeCactusVal hl (nativeBCumulantDensity hl)
            (.node p.1.1 p.1.2 p.2) fs) (fun T => by cases T; rfl)]
        rw [Fintype.sum_sigma]
        -- Reindex `{V // 0 ∈ V}` to `(Finset.univ.filter (0 ∈ ·))`
        have hV_sum :
            (∑ V : {V : Finset (Fin (m + 1)) // (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ V},
              ∑ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
                nativeCactusVal hl (nativeBCumulantDensity hl) (.node V.1 V.2 ch) fs) =
            ∑ V ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
                (fun V => (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ V),
              ∫ xs : Fin V.card → ℝ, nativeBCumulantDensity hl xs *
                (∏ s : Fin V.card,
                  fs (outerIdx V s) (xs s) *
                    (condExpPoly q (abWord (gapSubfun V ns (finCycPrev s)))).eval (xs s))
                ∂(Measure.pi fun _ : Fin V.card => μ) := by
          let S0' : Finset (Finset (Fin (m + 1))) :=
            (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
              (fun V => (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ V)
          rw [← Finset.sum_attach S0']
          let eS0 : {V : Finset (Fin (m + 1)) // (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ V} ≃ {V // V ∈ S0'} :=
            ⟨fun V => ⟨V.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩⟩,
             fun V => ⟨V.1, (Finset.mem_filter.mp V.2).2⟩,
             fun _ => rfl, fun _ => rfl⟩
          refine Fintype.sum_equiv eS0 _ _ fun ⟨V, h0⟩ => ?_
          have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
          -- Expand each `nativeCactusVal` via `nativeCactusVal_node_eq_pi_integral`
          simp_rw [nativeCactusVal_node_eq_pi_integral hl (nativeBCumulantDensity_continuousOn hl) V h0 _ fs
            (fun i => (Polynomial.continuous _).continuousOn)]
          -- Pull the finite sum over `ch` inside the integral
          have hint_ch : ∀ ch : (∀ t : Fin V.card, RootedCactus (gapLen V t)),
              Integrable (fun xs : Fin V.card → ℝ =>
                nativeBCumulantDensity hl xs *
                  ∏ s : Fin V.card,
                    fs (outerIdx V s) (xs s) *
                      nativeCactusCondFn hl (nativeBCumulantDensity hl) (ch (finCycPrev s))
                        (gapSubfun V fs (finCycPrev s)) (xs s))
                (Measure.pi fun _ : Fin V.card => μ) := by
            intro ch
            refine qLaw_pi_integrable_of_continuousOn hl ((nativeBCumulantDensity_continuousOn hl V.card).mul
              (continuousOn_finset_prod Finset.univ fun s _ => ?_))
            have hch_c := nativeCactusCondFn_continuousOn hl (nativeBCumulantDensity_continuousOn hl)
              (ch (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (fun _ => (Polynomial.continuous _).continuousOn)
            let Kpi : Set (Fin V.card → ℝ) := Set.pi Set.univ fun _ : Fin V.card => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
            have hmaps : Set.MapsTo (fun xs : Fin V.card → ℝ => xs s) Kpi (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
              fun xs hxs => hxs s (Set.mem_univ _)
            exact ((Polynomial.continuous _).continuousOn.comp (continuous_apply s).continuousOn hmaps).mul
              (hch_c.comp (continuous_apply s).continuousOn hmaps)
          rw [← integral_finset_sum Finset.univ (fun ch _ => hint_ch ch)]
          -- Now apply `Fintype.prod_sum` pointwise and the IH on every gap `finCycPrev s`!
          refine integral_congr_ae ?_
          have hgap_ae : ∀ s : Fin V.card,
              ∀ᵐ xs ∂(Measure.pi fun _ : Fin V.card => μ),
                (condExpPoly q (abWord (gapSubfun V ns (finCycPrev s)))).eval (xs s) =
                  ∑ T : RootedCactus (gapLen V (finCycPrev s)),
                    nativeCactusCondFn hl (nativeBCumulantDensity hl) T
                      (gapSubfun V fs (finCycPrev s)) (xs s) := fun s => by
            have hlt : gapLen V (finCycPrev s) < m + 1 := gapLen_lt V (finCycPrev s)
            have hae1 := (ih (gapLen V (finCycPrev s)) hlt).1 (gapSubfun V ns (finCycPrev s))
            have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin V.card => μ) s
            exact hmp.quasiMeasurePreserving.ae hae1
          filter_upwards [ae_all_iff.mpr hgap_ae] with xs hxs
          rw [← Finset.mul_sum]
          congr 1
          -- Show `∑ ch, ∏ s, fs ... * condFn (ch (finCycPrev s)) ... = ∏ s, fs ... * ∑ T, condFn T ...`!
          have hrew_prod : ∀ ch : (∀ t : Fin V.card, RootedCactus (gapLen V t)),
              (∏ s : Fin V.card,
                fs (outerIdx V s) (xs s) *
                  nativeCactusCondFn hl (nativeBCumulantDensity hl) (ch (finCycPrev s))
                    (gapSubfun V fs (finCycPrev s)) (xs s)) =
              ∏ t : Fin V.card,
                fs (outerIdx V (finCycNext t)) (xs (finCycNext t)) *
                  nativeCactusCondFn hl (nativeBCumulantDensity hl) (ch t)
                    (gapSubfun V fs t) (xs (finCycNext t)) := by
            intro ch
            refine Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_
            simp [finCycEquiv, finCycNext_finCycPrev]
          simp_rw [hrew_prod]
          rw [← Fintype.prod_sum (fun t T =>
            fs (outerIdx V (finCycNext t)) (xs (finCycNext t)) *
              nativeCactusCondFn hl (nativeBCumulantDensity hl) T
                (gapSubfun V fs t) (xs (finCycNext t)))]
          refine Fintype.prod_equiv (finCycEquiv V.card) _ _ fun t => ?_
          rw [← Finset.mul_sum]
          have hst : finCycPrev (finCycNext t) = t := finCycPrev_finCycNext t
          have hxs_t := hxs (finCycNext t)
          change fs (outerIdx V (finCycNext t)) (xs (finCycNext t)) *
              ∑ i, nativeCactusCondFn hl (nativeBCumulantDensity hl) i (gapSubfun V fs t) (xs (finCycNext t)) =
            fs (outerIdx V (finCycNext t)) (xs (finCycNext t)) *
              (condExpPoly q (abWord (gapSubfun V ns (finCycPrev (finCycNext t))))).eval (xs (finCycNext t))
          rw [hxs_t, hst]
        exact hV_sum.symm
      -- Part B: Lift `htrace_H` from `q`-Hermite monomials to arbitrary `ps : Fin (m + 1) → Polynomial ℝ`!
      have htrace_poly : ∀ ps : Fin (m + 1) → Polynomial ℝ,
          synchronizedTrace (nativeQ q)
              ((List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (ps i) * genB2S).prod) =
            ∑ T : RootedCactus (m + 1),
              nativeCactusVal hl (nativeBCumulantDensity hl) T (fun i x => (ps i).eval x) := by
        intro ps0_arg
        -- Prove by induction on the number `j` of slots where `ps i` is arbitrary (slots `≥ j` are `qHermitePoly q (ns i)`)!
        have hstep : ∀ (j : ℕ), j ≤ m + 1 →
            ∀ (ps : Fin (m + 1) → Polynomial ℝ),
              (∀ i : Fin (m + 1), j ≤ i.val → ∃ n : ℕ, ps i = qHermitePoly q n) →
              synchronizedTrace (nativeQ q)
                  ((List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (ps i) * genB2S).prod) =
                ∑ T : RootedCactus (m + 1),
                  nativeCactusVal hl (nativeBCumulantDensity hl) T (fun i x => (ps i).eval x) := by
          intro j
          induction j with
          | zero =>
            intro _ ps hps
            choose ns hns using fun i : Fin (m + 1) => hps i (Nat.zero_le _)
            have hps_eq : ps = fun i => qHermitePoly q (ns i) := funext hns
            rw [hps_eq]
            have hprod_eq : (List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (qHermitePoly q (ns i)) * genB2S).prod =
                mixedAlg q (abWord ns) := by
              rw [mixedAlg_abWord]
              congr 1; refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
              simp only [List.getElem_ofFn, evalPolyA_qHermitePoly]
            rw [hprod_eq]
            exact htrace_H ns
          | succ r ihr =>
            intro hrle ps hps
            let i₀ : Fin (m + 1) := ⟨r, hrle⟩
            let P₀ : Polynomial ℝ := ps i₀
            have hrec := qHermiteCoeffs_reconstruct q P₀.natDegree P₀ le_rfl
            have hps_self : Function.update ps i₀
                (∑ k : Fin (P₀.natDegree + 1),
                  Polynomial.C ((qHermiteCoeffs q P₀.natDegree P₀).get (k.cast (qHermiteCoeffs_length q P₀.natDegree P₀).symm)) *
                    qHermitePoly q k.val) = ps := by
              rw [← hrec]; exact Function.update_eq_self i₀ ps
            have hres := native_cactus_poly_slot_linear_step hl ps i₀
              (Finset.univ : Finset (Fin (P₀.natDegree + 1)))
              (fun k => (qHermiteCoeffs q P₀.natDegree P₀).get (k.cast (qHermiteCoeffs_length q P₀.natDegree P₀).symm))
              (fun k => qHermitePoly q k.val) (fun k _ => by
                refine ihr (Nat.le_of_succ_le hrle) (Function.update ps i₀ (qHermitePoly q k.val)) fun i hi => ?_
                by_cases heq : i = i₀
                · subst heq; exact ⟨k.val, by simp⟩
                · rw [Function.update_of_ne heq]
                  exact hps i (by have : i.val ≠ r := fun h => heq (Fin.ext h); omega))
            rw [hps_self] at hres
            exact hres
        exact hstep (m + 1) le_rfl ps0_arg (fun i hi => absurd i.isLt (not_lt.mpr hi))
      -- Part C: Deduce the `condExpPoly` a.e. cactus identity at `m + 1` by testing against `qHermitePoly q m₀`!
      refine ⟨fun ns => ?_, htrace_poly⟩
      refine ae_eq_of_integral_qHermite_eq hl (Polynomial.continuous _).continuousOn
        (continuousOn_finset_sum Finset.univ fun T _ =>
          nativeCactusCondFn_continuousOn hl (nativeBCumulantDensity_continuousOn hl) T _
            (fun _ => (Polynomial.continuous _).continuousOn)) fun m₀ => ?_
      rw [integral_qHermite_mul_condExpPoly hl (abWord ns) m₀]
      -- LHS = `synchronizedTrace (H_{m₀} * mixedAlg (abWord ns))` = `htrace_poly` with slot 0 multiplied by `H_{m₀}`!
      let ps0 : Fin (m + 1) → Polynomial ℝ :=
        fun i => if i = 0 then qHermitePoly q m₀ * qHermitePoly q (ns 0) else qHermitePoly q (ns i)
      have halg_eq : qHermiteAlg (c := 2) q m₀ * mixedAlg q (abWord ns) =
          (List.ofFn fun i : Fin (m + 1) => evalPolyA (c := 2) (ps0 i) * genB2S).prod := by
        rw [mixedAlg_abWord, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← mul_assoc]
        congr 1
        · simp only [ps0, ↓reduceIte, evalPolyA, map_mul, ← mul_assoc]
          rw [← evalPolyA_qHermitePoly q m₀, ← evalPolyA_qHermitePoly q (ns 0)]
          rfl
        · congr 1; refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn, ps0, Fin.succ_ne_zero, ↓reduceIte, evalPolyA_qHermitePoly]
      rw [halg_eq, htrace_poly ps0]
      simp_rw [Finset.mul_sum]
      rw [integral_finset_sum Finset.univ (fun T _ =>
        qLaw_integrable_mul_of_continuousOn hl (Polynomial.continuous _).continuousOn
          (nativeCactusCondFn_continuousOn hl (nativeBCumulantDensity_continuousOn hl) T _
            (fun _ => (Polynomial.continuous _).continuousOn)))]
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold nativeCactusVal
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
      have hps0_eval : (fun i x => (ps0 i).eval x) =
          (fun i x => if i = 0 then (qHermitePoly q m₀).eval x * (qHermitePoly q (ns 0)).eval x
            else (qHermitePoly q (ns i)).eval x) := by
        funext i x; dsimp only [ps0]; split_ifs <;> simp
      rw [hps0_eval]
      exact nativeCactusCondFn_mul_slot0 hl (nativeBCumulantDensity hl) T
        (fun i x => (qHermitePoly q (ns i)).eval x) (fun x => (qHermitePoly q m₀).eval x) x₀

/-- Exact `RootedCactus` expansion of `synchronizedTrace` for any polynomial `A`-insertions! -/
theorem synchronizedTrace_abPoly_eq_sum_cactus {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (ps : Fin k → Polynomial ℝ) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam))
        ((List.ofFn fun i : Fin k => evalPolyA (c := 2) (ps i) * genB2S).prod) =
      ∑ T : RootedCactus k,
        nativeCactusVal hl (nativeBCumulantDensity hl) T (fun i x => (ps i).eval x) :=
  (native_cactus_joint_induction hl k).2 ps

/-- **Exact `RootedCactus` expansion of `Pinch.state (canonicalHeatQ lam) (polyFieldWord (List.ofFn ps))`!** -/
theorem pinch_state_polyFieldWord_eq_sum_cactus {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (ps : Fin k → Polynomial ℝ) :
    Pinch.state (canonicalHeatQ lam) (polyFieldWord (List.ofFn ps)) =
      ∑ T : RootedCactus k,
        nativeCactusVal hl (nativeBCumulantDensity hl) T (fun i x => (ps i).eval x) := by
  rw [pinch_state_polyFieldWord_eq_synchronizedTrace (canonicalHeatQ lam) (List.ofFn ps)]
  have hlist : ((List.ofFn ps).map fun p => evalPolyA (c := 2) p * FreeAlgebra.ι ℝ (1 : Fin 2)) =
      List.ofFn fun i : Fin k => evalPolyA (c := 2) (ps i) * genB2S := by
    rw [List.map_ofFn]; rfl
  rw [hlist]
  exact synchronizedTrace_abPoly_eq_sum_cactus hl ps

end NativeCactusExpansion

end SixBirdsBH.Replica.Gravitational.WallChart

