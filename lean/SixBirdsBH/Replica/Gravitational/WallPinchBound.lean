import SixBirdsBH.Replica.Gravitational.WallPinchComparison

/-!
# M4C.2 File 1: Uniform Pinned Absolute Mass, Centroid Discrepancy, and Chart Removal (`WallPinchBound`)

Proves the resolution-independent repeated-middle connected absolute-mass and centroid-discrepancy
estimates without any `J₀, K, h, D / n_*` amplification, and removes the realized chart dependence:

1. Exact repeated-middle Kreweras marginalization (`pinch_krew_sum_eq_old_avg`):
   collapsing `D p_v^2 / (n_v + 1) = p_v * n_v / (n_v + 1) ≤ p_v` and summing out the `r - 1`
   independent new labels via `WallFactoryCells.card_old_marginal` yields an exact `(J₀⁻¹)^{r-1}`
   average over old-label assignments `β` with `β c₂ = β c₀` (`c₂ ≠ c₀`).
2. Applying `cumulantProdFlat_sub_cent_krew_bounds` (clause 2, multiplying by a single `J₀`) gives
   `C_krew * (ε_arr + J₀ * d₀^2)` for the centroid discrepancy, and pointwise boundedness of
   `cumulantProdFlatCent` through degree 12 gives uniform `M_cent` (and `M_cent + C_krew * (ε_arr + J₀ * d₀^2)`
   for `‖cumulantProdFlat‖`).
3. Uniform chart removal with `t ≥ hsNorm s ξ`:
   - Off-mask `β = 0` (`WallChartResponseKernel`), so no global `|β - 1|` estimate is used; cubic
     edges use `‖β‖ ≤ 1` multiplied by `4 * C_dress * t` for an `O(t)` price.
   - Linear edges rescale `chartEventE` to obtain `‖chartAlpha u v - 1‖ ≤ A_* * t + G_* * t^2`
     (with `chartAlpha = 1` identically off-mask).
4. Reduces `pinchConnectedGamma` at `realizedEdges` to `pinchLinearCentGamma` (all-linear, unit
   weights, centroid cumulant `cumulantProdFlatCent`) up to `B_F * C_bd * (t + t^2 + ε_arr + J₀ * d₀^2)`.
-/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles

set_option maxHeartbeats 800000

section DefinitionsAndMarginals

/-- Exact all-linear, unit-weight, centroid-cumulant repeated-middle receiver on `Fin J₀ × Fin J`. -/
def pinchLinearCentGamma {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀)
    {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (F : ∀ v, E v → ∀ u w, E u → E w → ℝ) (D : ℝ) (p : Fin J₀ × Fin J → ℝ) : ℝ :=
  ∑ v : Fin J₀ × Fin J, ∑ u : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J,
    if u ≠ v ∧ w ≠ v ∧ u ≠ w then
      Joint.weightMean F v u w *
        (D * (∑ T : RootedCactus 4,
          if DistinctCorners false false false false T then
            (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 =>
                ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod).re
          else 0)) /
        (Joint.size (E v) + 1)
    else 0

/-- Exact old marginal of the empirical joint probabilities `p_emp (a, b) = n_{a,b} / D`. -/
theorem empProb_old_marginal {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (a : Fin J₀) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    ∑ b : Fin J, Joint.size (FibreOf sl (a, b)) / (D : ℝ) = (J₀ : ℝ)⁻¹ := by
  intro sl
  rw [← Finset.sum_div]
  have hcard : (∑ b : Fin J, Joint.size (FibreOf sl (a, b))) = ((D / J₀ : ℕ) : ℝ) := by
    unfold Joint.size
    rw [← Nat.cast_sum, card_old_marginal hD hJ₀ hJ hJ₀D hJD perm a]
  rw [hcard, Nat.cast_div hJ₀D (by positivity)]
  have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDp]

/-- Exact elementary contraction of the repeated-middle probability factor against `n_v + 1`. -/
theorem pinch_denom_mul_empProb_le_one (D : ℝ) (hD : 0 < D) (n : ℕ) :
    D / ((n : ℝ) + 1) * ((n : ℝ) / D) ≤ 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  rw [show D / ((n : ℝ) + 1) * ((n : ℝ) / D) = (n : ℝ) / ((n : ℝ) + 1) by field_simp [hD.ne']]
  exact (div_le_one hn1).mpr (le_add_of_nonneg_right zero_le_one)

/-- Pointwise bound on `cumulantProdFlatCent` through degree 12, uniform in `J₀` and `αs`. -/
theorem exists_cumulantProdFlatCent_bound {lam : ℝ} (hl : 0 < lam) :
    ∃ M_cent : ℝ, 1 ≤ M_cent ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}, k + 1 ≤ 12 →
        ∀ (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀),
          ‖cumulantProdFlatCent hl hJ₀ T αs‖ ≤ M_cent := by
  let B : ℝ := (∑ r : Fin 13, |(nativeQCumulant_chebRep hl r.val).norm|) + 1
  have hB1 : 1 ≤ B := le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) le_rfl
  refine ⟨B ^ 12, one_le_pow₀ hB1, fun {J₀} hJ₀ {k} hk T αs => ?_⟩
  unfold cumulantProdFlatCent
  rw [norm_prod]
  let P := cactusToNCPFun T
  have hcard_le_n : ∀ A ∈ cactusBlockSet T, A.card ≤ k + 1 := fun A _ => by
    simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hblock : ∀ A ∈ cactusBlockSet T, ‖blockCumulantFlatCent hl hJ₀ A.card (outerBlockLabels A αs)‖ ≤ B := by
    intro A hA
    unfold blockCumulantFlatCent
    split_ifs
    · simpa using hB1
    · unfold nativeCumulantCentroid
      split_ifs
      · simp only [norm_zero]; linarith only [hB1]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hmem : ∀ j : Fin A.card, coarseCentroid hl hJ₀ (outerBlockLabels A αs j) ∈
            Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => coarseCentroid_mem hl hJ₀ _
        have hle := nativeQCumulantDensity_abs_le hl hmem
        have hA13 : A.card < 13 := by have := hcard_le_n A hA; omega
        have hBge : |(nativeQCumulant_chebRep hl A.card).norm| ≤ B :=
          le_add_of_le_of_nonneg
            (Finset.single_le_sum (f := fun r : Fin 13 => |(nativeQCumulant_chebRep hl r.val).norm|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨A.card, hA13⟩))
            zero_le_one
        exact hle.trans ((le_abs_self _).trans hBge)
  have hset_card : (cactusBlockSet T).card ≤ k + 1 := by
    have hsum : ∑ A ∈ cactusBlockSet T, A.card = k + 1 := by
      have hunion : P.blocks.biUnion id = Finset.univ := by
        ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]; exact P.cover i
      exact (Finset.card_biUnion P.disjoint).symm.trans (by rw [hunion, Finset.card_univ, Fintype.card_fin])
    have hpos : ∀ A ∈ cactusBlockSet T, 1 ≤ A.card := fun A hA =>
      Finset.one_le_card.mpr (P.nonempty A hA)
    calc (cactusBlockSet T).card = ∑ _A ∈ cactusBlockSet T, 1 := by simp
      _ ≤ ∑ A ∈ cactusBlockSet T, A.card := Finset.sum_le_sum hpos
      _ = k + 1 := hsum
  calc ∏ A ∈ cactusBlockSet T, ‖blockCumulantFlatCent hl hJ₀ A.card (outerBlockLabels A αs)‖
      ≤ ∏ _A ∈ cactusBlockSet T, B := Finset.prod_le_prod (fun _ _ => norm_nonneg _) hblock
    _ = B ^ (cactusBlockSet T).card := by simp
    _ ≤ B ^ 12 := pow_le_pow_right₀ hB1 (hset_card.trans hk)

/-- **Exact Repeated-Middle New-Label Marginalization:**
summing `(∏_{c ≠ c₂} p (zs c)) * f (fun c => (zs c).1)` over all `zs` with `zs c₂ = zs c₀`
(`c₂ ≠ c₀`) gives `(J₀⁻¹)^{r - 1}` times the sum of `f β` over old-label tuples with `β c₂ = β c₀`. -/
theorem sum_prod_erase_eq_old_avg {J₀ J r : ℕ} {c₀ c₂ : Fin r} (hne : c₂ ≠ c₀)
    {p : Fin J₀ × Fin J → ℝ} (hmarg : ∀ a : Fin J₀, ∑ b : Fin J, p (a, b) = (J₀ : ℝ)⁻¹)
    (f : (Fin r → Fin J₀) → ℝ) :
    ∑ zs ∈ Finset.univ.filter (fun zs : Fin r → Fin J₀ × Fin J => zs c₂ = zs c₀),
        (∏ c ∈ Finset.univ.erase c₂, p (zs c)) * f (fun c => (zs c).1) =
      ((J₀ : ℝ)⁻¹ ^ (r - 1)) *
        ∑ β ∈ Finset.univ.filter (fun β : Fin r → Fin J₀ => β c₂ = β c₀), f β := by
  let S : Finset (Fin r) := Finset.univ.erase c₂
  have hc₀S : c₀ ∈ S := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₀⟩
  have hScard : S.card = r - 1 := by simp [S, Fintype.card_fin]
  let lift {α : Type} (g : S → α) : Fin r → α := fun c =>
    if hc : c = c₂ then g ⟨c₀, hc₀S⟩ else g ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩⟩
  have hlift_c2 : ∀ {α : Type} (g : S → α), lift g c₂ = lift g c₀ := by
    intro α g; simp [lift, hne.symm]
  have hlift_apply : ∀ {α : Type} (g : S → α) (s : S), lift g s.1 = g s := by
    intro α g s; have hs := (Finset.mem_erase.mp s.2).1; simp [lift, hs]
  let eOld : (S → Fin J₀) ≃ {β : Fin r → Fin J₀ // β c₂ = β c₀} :=
    { toFun := fun α => ⟨lift α, hlift_c2 α⟩
      invFun := fun β s => β.1 s.1
      left_inv := fun α => funext fun s => hlift_apply α s
      right_inv := fun β => Subtype.ext <| funext fun c => by
        by_cases hc : c = c₂
        · subst hc; simp [lift, β.2]
        · simp [lift, hc] }
  let ePair : ((S → Fin J₀) × (S → Fin J)) ≃ {zs : Fin r → Fin J₀ × Fin J // zs c₂ = zs c₀} :=
    { toFun := fun ⟨α, γ⟩ => ⟨lift (fun s => (α s, γ s)), hlift_c2 (fun s => (α s, γ s))⟩
      invFun := fun zs => (fun s => (zs.1 s.1).1, fun s => (zs.1 s.1).2)
      left_inv := fun ⟨α, γ⟩ => by ext s <;> simp [hlift_apply]
      right_inv := fun zs => Subtype.ext <| funext fun c => by
        by_cases hc : c = c₂
        · subst hc; simp [lift, zs.2]
        · simp [lift, hc] }
  rw [Finset.sum_subtype (Finset.univ.filter fun zs : Fin r → Fin J₀ × Fin J => zs c₂ = zs c₀)
      (p := fun zs : Fin r → Fin J₀ × Fin J => zs c₂ = zs c₀) (by simp),
    Finset.sum_subtype (Finset.univ.filter fun β : Fin r → Fin J₀ => β c₂ = β c₀)
      (p := fun β : Fin r → Fin J₀ => β c₂ = β c₀) (by simp)]
  rw [← ePair.sum_comp, ← eOld.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ α : S → Fin J₀,
      ∑ γ : S → Fin J,
        (∏ c ∈ S, p ((ePair (α, γ)).1 c)) * f (fun c => ((ePair (α, γ)).1 c).1) =
        ((J₀ : ℝ)⁻¹ ^ (r - 1)) * f (eOld α).1 := by
    intro α
    have hf_eq : ∀ γ : S → Fin J, (fun c => ((ePair (α, γ)).1 c).1) = (eOld α).1 := by
      intro γ; funext c; by_cases hc : c = c₂ <;> simp [ePair, eOld, lift, hc]
    simp_rw [hf_eq, ← Finset.sum_mul]
    congr 1
    have hp_eq : ∀ γ : S → Fin J, (∏ c ∈ S, p ((ePair (α, γ)).1 c)) = ∏ s : S, p (α s, γ s) := by
      intro γ
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun s _ => congrArg p (hlift_apply (fun t => (α t, γ t)) s)
    calc ∑ γ : S → Fin J, ∏ c ∈ S, p ((ePair (α, γ)).1 c)
        = ∑ γ : S → Fin J, ∏ s : S, p (α s, γ s) := Finset.sum_congr rfl fun γ _ => hp_eq γ
      _ = ∏ s : S, ∑ b : Fin J, p (α s, b) := (Fintype.prod_sum fun s b => p (α s, b)).symm
      _ = ∏ _s : S, (J₀ : ℝ)⁻¹ := Finset.prod_congr rfl fun s _ => hmarg (α s)
      _ = (J₀ : ℝ)⁻¹ ^ (r - 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
  exact (Finset.sum_congr rfl fun α _ => hinner α).trans (Finset.mul_sum ..).symm

/-- **First M4C.2 Checkpoint — Resolution-Independent Repeated-Middle Single-Cactus Sum:**
for any `b₁, b₂, b₃, b₄ : Bool`, any `T : RootedCactus (fourEdgeLen + 1)` with `DistinctCorners`,
and any nonnegative `f : (Fin (k + 1) → Fin J₀) → ℝ`, the weighted empirical sum over `(v, u, w)`
and `aux₁, aux₂, aux₃, aux₄` with denominator `n_v + 1` is bounded by
`((J₀⁻¹)^{krewLen T - 1}) * ∑_{β : β c₂ = β c₀} f (β ∘ krewIdx T)` with zero `J₀, K, h, D/n_*` loss! -/
theorem pinch_single_cactus_abs_sum_le {J₀ J : ℕ} (_hJ₀ : 0 < J₀) (hJ : 0 < J)
    {D : ℝ} (hD : 0 < D)
    {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (hmarg : ∀ a : Fin J₀, ∑ b : Fin J, Joint.size (E (a, b)) / D = (J₀ : ℝ)⁻¹)
    (b₁ b₂ b₃ b₄ : Bool)
    (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1))
    (hT : DistinctCorners b₁ b₂ b₃ b₄ T)
    (f : (Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀) → ℝ)
    (hf : ∀ αs, 0 ≤ f αs) :
    let p : Fin J₀ × Fin J → ℝ := fun u => Joint.size (E u) / D
    let c₀ := krewIdx T (corner0 b₁ b₂ b₃ b₄)
    let c₂ := krewIdx T (corner2 b₁ b₂ b₃ b₄)
    ∑ v : Fin J₀ × Fin J, ∑ u : Fin J₀ × Fin J, ∑ w : Fin J₀ × Fin J,
      ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
      ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
        (D / (Joint.size (E v) + 1)) *
          ‖((krewerasBlocks T).map fun B =>
              krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
          f (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1) ≤
      ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1)) *
        ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β c₂ = β c₀),
          f (β ∘ krewIdx T) := by
  intro p c₀ c₂
  have hne : c₂ ≠ c₀ := fun heq => hT.2.1 ((krewIdx_eq_iff T _ _).mp heq.symm)
  let eW := fourEdgeWordEquiv (J₀ := J₀) hJ b₁ b₂ b₃ b₄
  let k := fourEdgeLen b₁ b₂ b₃ b₄
  let term (xs : Fin (k + 1) → Fin J₀ × Fin J) : ℝ :=
    (D / (Joint.size (E (xs (corner0 b₁ b₂ b₃ b₄))) + 1)) *
      ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod‖ *
      f (fun i => (xs i).1)
  have hterm_nn : ∀ xs, 0 ≤ term xs := fun xs =>
    mul_nonneg (mul_nonneg (div_nonneg hD.le (Nat.cast_add_one_pos _).le) (norm_nonneg _)) (hf _)
  have hp_nn : ∀ z, 0 ≤ p z := fun z => div_nonneg (Nat.cast_nonneg _) hD.le
  -- Embed `(v, u, w, aux₄, aux₃, aux₂, aux₁)` into `{xs // xs corner0 = xs corner2}` via `eW`.
  let ι : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
      EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J →
      (Fin (k + 1) → Fin J₀ × Fin J) := fun t =>
    fourEdgeWord hJ b₁ b₂ b₃ b₄ t.1 t.2.2.1 t.1 t.2.1 t.2.2.2.2.2.2 t.2.2.2.2.2.1 t.2.2.2.2.1 t.2.2.2.1
  have hι_inj : Function.Injective ι := by
    rintro ⟨v₁, u₁, w₁, a₄₁, a₃₁, a₂₁, a₁₁⟩ ⟨v₂, u₂, w₂, a₄₂, a₃₂, a₂₂, a₁₂⟩ h
    have h' := eW.injective (show eW (v₁, w₁, v₁, u₁, a₁₁, a₂₁, a₃₁, a₄₁) =
      eW (v₂, w₂, v₂, u₂, a₁₂, a₂₂, a₃₂, a₄₂) from h)
    simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨h'.1, h'.2.2.2.1, h'.2.1, h'.2.2.2.2.2.2.2, h'.2.2.2.2.2.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.1⟩
  have hι_eq : ∀ t, ι t (corner0 b₁ b₂ b₃ b₄) = t.1 ∧ ι t (corner2 b₁ b₂ b₃ b₄) = t.1 := by
    intro t
    have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ t.1 t.2.2.1 t.1 t.2.1
      t.2.2.2.2.2.2 t.2.2.2.2.2.1 t.2.2.2.2.1 t.2.2.2.1
    exact ⟨hc.1, hc.2.2.1⟩
  let X02 : Finset (Fin (k + 1) → Fin J₀ × Fin J) :=
    Finset.univ.filter fun xs => xs (corner0 b₁ b₂ b₃ b₄) = xs (corner2 b₁ b₂ b₃ b₄)
  have hflat : (∑ v, ∑ u, ∑ w, ∑ aux₄, ∑ aux₃, ∑ aux₂, ∑ aux₁,
      (D / (Joint.size (E v) + 1)) *
        ‖((krewerasBlocks T).map fun B =>
            krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
        f (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1)) =
      ∑ t, term (ι t) := by
    simp only [← Fintype.sum_prod_type', term]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(hι_eq t).1]
  have hstep1 : ∑ t, term (ι t) ≤ ∑ xs ∈ X02, term xs := by
    rw [← Finset.sum_image (f := term) (g := ι) (fun a _ b _ h => hι_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun xs hxs => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hι_eq t).1.trans (hι_eq t).2.symm⟩)
      (fun xs _ _ => hterm_nn xs)
  -- Restrict `X02` to `zs ∘ krewIdx T` with `zs c₂ = zs c₀`.
  let Z02 : Finset (Fin (krewLen T) → Fin J₀ × Fin J) :=
    Finset.univ.filter fun zs => zs c₂ = zs c₀
  let emb (zs : Fin (krewLen T) → Fin J₀ × Fin J) : Fin (k + 1) → Fin J₀ × Fin J := zs ∘ krewIdx T
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h => funext fun c => by
    have := congrFun h (krewRep T c)
    simpa [emb, krewIdx_krewRep] using this
  have hstep2 : ∑ xs ∈ X02, term xs ≤ ∑ zs ∈ Z02, term (emb zs) := by
    rw [← Finset.sum_image (f := term) (g := emb) (fun a _ b _ h => hemb_inj h)]
    rw [← Finset.sum_filter_ne_zero (s := X02)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun xs hxs => ?_) (fun xs _ _ => hterm_nn xs)
    obtain ⟨hmem, hne0⟩ := Finset.mem_filter.mp hxs
    have hwn0 : ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod ≠ 0 := by
      intro h0; apply hne0; simp [term, h0]
    have hcomp := eq_comp_krewIdx_of_krewerasWeight_ne_zero hwn0
    refine Finset.mem_image.mpr ⟨fun c => xs (krewRep T c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcomp.symm⟩
    have hc02 := (Finset.mem_filter.mp hmem).2
    have h0 := congrFun hcomp (corner0 b₁ b₂ b₃ b₄)
    have h2 := congrFun hcomp (corner2 b₁ b₂ b₃ b₄)
    dsimp only [Function.comp_apply] at h0 h2
    exact h2.symm.trans (hc02.symm.trans h0)
  have hstep3 : ∑ zs ∈ Z02, term (emb zs) ≤
      ∑ zs ∈ Z02, (∏ c ∈ Finset.univ.erase c₂, p (zs c)) * f ((fun c => (zs c).1) ∘ krewIdx T) := by
    refine Finset.sum_le_sum fun zs hzs => ?_
    have hzc : zs c₂ = zs c₀ := (Finset.mem_filter.mp hzs).2
    have hprod_eq : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p (emb zs) B).prod‖ =
        ∏ c : Fin (krewLen T), p (zs c) := by
      rw [krewerasWeight_prod_comp_krewIdx, norm_prod]
      exact Finset.prod_congr rfl fun c _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn _)]
    have hprod_split : (∏ c : Fin (krewLen T), p (zs c)) =
        p (zs c₀) * ∏ c ∈ Finset.univ.erase c₂, p (zs c) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun c => p (zs c)) (Finset.mem_univ c₂), hzc]
    have hcancel : D / (Joint.size (E (zs c₀)) + 1) * p (zs c₀) ≤ 1 :=
      pinch_denom_mul_empProb_le_one D hD (Fintype.card (E (zs c₀)))
    dsimp only [term, emb, Function.comp_apply]
    rw [hprod_eq, hprod_split, ← mul_assoc (D / _)]
    have hprod_nn : 0 ≤ ∏ c ∈ Finset.univ.erase c₂, p (zs c) := Finset.prod_nonneg fun c _ => hp_nn _
    have hmul : D / (Joint.size (E (zs c₀)) + 1) * p (zs c₀) * (∏ c ∈ Finset.univ.erase c₂, p (zs c)) ≤
        ∏ c ∈ Finset.univ.erase c₂, p (zs c) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hcancel hprod_nn
    exact mul_le_mul_of_nonneg_right hmul (hf _)
  have hstep4 := sum_prod_erase_eq_old_avg (p := p) hne hmarg (fun β => f (β ∘ krewIdx T))
  rw [hflat]
  exact (hstep1.trans (hstep2.trans hstep3)).trans_eq hstep4

/-- Resolution-independent repeated-middle bounds on centroid discrepancy, centroid norm, and raw
flat-cumulant norm for any single `DistinctCorners` cactus `T`. -/
theorem exists_pinch_cactus_uniform_bounds {lam : ℝ} (hl : 0 < lam) :
    ∃ C_p M_p : ℝ, 0 < C_p ∧ 1 ≤ M_p ∧
      ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {D : ℝ} (hD : 0 < D)
        {E : Fin J₀ × Fin J → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
        (hmarg : ∀ a : Fin J₀, ∑ b : Fin J, Joint.size (E (a, b)) / D = (J₀ : ℝ)⁻¹)
        (m : List (Fin J₀) → ℂ)
        (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
        (hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
        (b₁ b₂ b₃ b₄ : Bool),
        let p : Fin J₀ × Fin J → ℝ := fun u => Joint.size (E u) / D
        let ε_c := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
          (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
        (∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
          if DistinctCorners b₁ b₂ b₃ b₄ T then
            ∑ v, ∑ u, ∑ w, ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
              ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
                (D / (Joint.size (E v) + 1)) *
                  ‖((krewerasBlocks T).map fun B =>
                      krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
                  ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1) -
                    cumulantProdFlatCent hl hJ₀ T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1)‖
          else 0) ≤ C_p * ε_c ∧
        (∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
          if DistinctCorners b₁ b₂ b₃ b₄ T then
            ∑ v, ∑ u, ∑ w, ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
              ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
                (D / (Joint.size (E v) + 1)) *
                  ‖((krewerasBlocks T).map fun B =>
                      krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
                  ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1)‖
          else 0) ≤ M_p + C_p * ε_c := by
  obtain ⟨C_krew, _, hCk_pos, _, hkrew⟩ := cumulantProdFlat_sub_cent_krew_bounds hl
  obtain ⟨M_cent, hMc1, hcent⟩ := exists_cumulantProdFlatCent_bound hl
  let N_c : ℝ := (∑ r : Fin 13, (Fintype.card (RootedCactus r.val) : ℝ)) + 1
  have hNc1 : 1 ≤ N_c := le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) le_rfl
  refine ⟨N_c * C_krew, N_c * M_cent, mul_pos (by linarith only [hNc1]) hCk_pos,
    one_le_mul_of_one_le_of_one_le hNc1 hMc1,
    fun {J₀ J} hJ₀ hJ {D} hD {E} _ _ hmarg m hm1 hdisc_le1 b₁ b₂ b₃ b₄ => ?_⟩
  intro p ε_c
  have hk12 : fourEdgeLen b₁ b₂ b₃ b₄ + 1 ≤ 12 := by
    rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hcard_le : (Fintype.card (RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : ℝ) ≤ N_c :=
    le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun r : Fin 13 => (Fintype.card (RootedCactus r.val) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨fourEdgeLen b₁ b₂ b₃ b₄ + 1, by omega⟩))
      zero_le_one
  have hεc_nn : 0 ≤ ε_c := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (mul_nonneg hJ₀p.le (sq_nonneg _))
  have hdiff_T : ∀ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
      DistinctCorners b₁ b₂ b₃ b₄ T →
      ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1)) *
        ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
            β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤
        C_krew * ε_c := by
    intro T _
    have hkp : 1 ≤ krewLen T := krewLen_pos T
    have hpow : (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) = (J₀ : ℝ) * (J₀ : ℝ)⁻¹ ^ (krewLen T) := by
      conv_rhs => rw [show krewLen T = 1 + (krewLen T - 1) by omega, pow_add, pow_one, ← mul_assoc,
        mul_inv_cancel₀ hJ₀p.ne', one_mul]
    rw [hpow, mul_assoc]
    have hsub : ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
            β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤
        ∑ β : Fin (krewLen T) → Fin J₀,
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
    have hcl2 := (hkrew hJ₀ m hm1 hdisc_le1 hk12 T).2.1
    calc (J₀ : ℝ) * ((J₀ : ℝ)⁻¹ ^ krewLen T * _)
        ≤ (J₀ : ℝ) * ((J₀ : ℝ)⁻¹ ^ krewLen T * _) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (pow_nonneg (inv_nonneg.mpr hJ₀p.le) _)) hJ₀p.le
      _ ≤ (J₀ : ℝ) * (C_krew * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (coarseMeshDiam hl hJ₀) ^ 2)) := mul_le_mul_of_nonneg_left hcl2 hJ₀p.le
      _ = C_krew * ε_c := by dsimp only [ε_c]; field_simp [hJ₀p.ne']
  have hcent_T : ∀ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
      DistinctCorners b₁ b₂ b₃ b₄ T →
      ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1)) *
        ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
            β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
          ‖cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤ M_cent := by
    intro T hT
    have hne : krewIdx T (corner2 b₁ b₂ b₃ b₄) ≠ krewIdx T (corner0 b₁ b₂ b₃ b₄) :=
      fun heq => hT.2.1 ((krewIdx_eq_iff T _ _).mp heq.symm)
    let S := Finset.univ.erase (krewIdx T (corner2 b₁ b₂ b₃ b₄))
    have hfc : (Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
        β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄)))).card = J₀ ^ (krewLen T - 1) := by
      let hc₀S : krewIdx T (corner0 b₁ b₂ b₃ b₄) ∈ S := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      let eOld : (S → Fin J₀) ≃ {β : Fin (krewLen T) → Fin J₀ // β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))} :=
        { toFun := fun α => ⟨fun c => if hc : c = krewIdx T (corner2 b₁ b₂ b₃ b₄) then α ⟨_, hc₀S⟩ else α ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩, by simp [hne.symm]⟩
          invFun := fun β s => β.1 s.1
          left_inv := fun α => funext fun s => by have hs := (Finset.mem_erase.mp s.2).1; simp [hs]
          right_inv := fun β => Subtype.ext <| funext fun c => by
            by_cases hc : c = krewIdx T (corner2 b₁ b₂ b₃ b₄)
            · subst hc; simp [β.2]
            · simp [hc] }
      rw [← Fintype.card_subtype, ← Fintype.card_congr eOld, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe]
      simp [S, Fintype.card_fin]
    calc _ ≤ ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1)) *
            ∑ _β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
              β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))), M_cent :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hcent hJ₀ hk12 T _) (pow_nonneg (inv_nonneg.mpr hJ₀p.le) _)
      _ = M_cent := by
          rw [Finset.sum_const, nsmul_eq_mul, hfc, Nat.cast_pow, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hJ₀p.ne', one_pow, one_mul]
  constructor
  · refine (Finset.sum_le_sum (g := fun _ => C_krew * ε_c) fun T _ => ?_).trans ?_
    · split_ifs with hT
      · exact (pinch_single_cactus_abs_sum_le hJ₀ hJ hD hmarg b₁ b₂ b₃ b₄ T hT
          (fun αs => ‖cumulantProdFlat J₀ m T αs - cumulantProdFlatCent hl hJ₀ T αs‖)
          (fun _ => norm_nonneg _)).trans (hdiff_T T hT)
      · exact mul_nonneg hCk_pos.le hεc_nn
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hCk_pos.le hεc_nn)
  · refine (Finset.sum_le_sum (g := fun _ => M_cent + C_krew * ε_c) fun T _ => ?_).trans ?_
    · split_ifs with hT
      · refine (pinch_single_cactus_abs_sum_le hJ₀ hJ hD hmarg b₁ b₂ b₃ b₄ T hT
          (fun αs => ‖cumulantProdFlat J₀ m T αs‖) (fun _ => norm_nonneg _)).trans ?_
        have htri : ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
                β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
              ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖ ≤
            (∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
                β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
              ‖cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖) +
            ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
                β (krewIdx T (corner2 b₁ b₂ b₃ b₄)) = β (krewIdx T (corner0 b₁ b₂ b₃ b₄))),
              ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun β _ => ?_
          have := norm_sub_le (cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T))
            (-cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T))
          simpa [sub_neg_eq_add, norm_neg, add_comm] using this
        calc _ ≤ _ := mul_le_mul_of_nonneg_left htri (pow_nonneg (inv_nonneg.mpr hJ₀p.le) _)
          _ = _ := mul_add _ _ _
          _ ≤ M_cent + C_krew * ε_c := add_le_add (hcent_T T hT) (hdiff_T T hT)
      · exact add_nonneg (by linarith only [hMc1]) (mul_nonneg hCk_pos.le hεc_nn)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (Fintype.card (RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : ℝ) * (M_cent + C_krew * ε_c)
          ≤ N_c * (M_cent + C_krew * ε_c) := mul_le_mul_of_nonneg_right hcard_le (add_nonneg (by linarith only [hMc1]) (mul_nonneg hCk_pos.le hεc_nn))
        _ = N_c * M_cent + (N_c * C_krew) * ε_c := by ring

end DefinitionsAndMarginals

section ChartRemoval

/-- Elementary inverse-square-root bound: `‖(√(1 + g))⁻¹ * (1 - a) - 1‖ ≤ ‖a‖ + g` for `g ≥ 0`. -/
theorem norm_inv_sqrt_one_sub_le (a : ℂ) {g : ℝ} (hg : 0 ≤ g) :
    ‖(((Real.sqrt (1 + g))⁻¹ : ℝ) : ℂ) * (1 - a) - 1‖ ≤ ‖a‖ + g := by
  set s := Real.sqrt (1 + g)
  have hs1 : 1 ≤ s := (Real.le_sqrt zero_le_one (by linarith only [hg])).mpr (by linarith only [hg])
  have hs_pos : 0 < s := by linarith only [hs1]
  have hinv_le1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hinv_sub : 0 ≤ 1 - s⁻¹ := by linarith only [hinv_le1]
  have hdiff : 1 - s⁻¹ ≤ g := by
    have hsq : s ^ 2 = 1 + g := Real.sq_sqrt (by linarith only [hg])
    have hsm1 : s - 1 ≤ g := by nlinarith only [hsq, hs1]
    rw [show 1 - s⁻¹ = (s - 1) / s by field_simp [hs_pos.ne']]
    exact (div_le_self (by linarith only [hs1]) hs1).trans hsm1
  have hrew : ((s⁻¹ : ℝ) : ℂ) * (1 - a) - 1 = (((s⁻¹ - 1 : ℝ) : ℂ)) - ((s⁻¹ : ℝ) : ℂ) * a := by
    push_cast; ring
  rw [hrew]
  have h1 : ‖(((s⁻¹ - 1 : ℝ) : ℂ))‖ ≤ g := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hinv_sub])]; linarith only [hdiff]
  have h2 : ‖((s⁻¹ : ℝ) : ℂ) * a‖ ≤ ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg a) hinv_le1
  exact (norm_sub_le _ _).trans (by linarith only [h1, h2])

/-- Uniform linear-edge deviation `‖chartAlpha u v - 1‖ ≤ A_* * t + G_* * t^2` from `chartEventE`
when `hsNorm s ξ ≤ t` (with `chartAlpha = 1` identically off the active mask). -/
theorem norm_chartAlpha_sub_one_le {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hd : 1 ≤ d)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) {s h : ℕ} {A_star G_star t : ℝ}
    (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (ht : 0 ≤ t)
    (perm : Equiv.Perm (Fin (2 ^ d))) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hE : chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U₀)
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (hnorm_ξ : hsNorm s ξ ≤ t)
    (u v : Fin J₀ × Fin J) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
    ‖chartAlpha (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v - 1‖ ≤ A_star * t + G_star * t ^ 2 := by
  intro sl Q_base Z_blk
  unfold chartAlpha
  by_cases hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v
  · rw [if_pos hcond]
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
    have hne_u : Nonempty (FibreOf sl u) := by
      by_contra h0
      have hsz : Joint.size (FibreOf sl u) = 0 := by simp [Joint.size, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h0)]
      have : prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v = 0 := by unfold prescribedMass; rw [if_neg hcond.1.symm, hsz]; simp
      linarith only [hcond.2, this]
    have hne_v : Nonempty (FibreOf sl v) := by
      by_contra h0
      have hsz : Joint.size (FibreOf sl v) = 0 := by simp [Joint.size, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h0)]
      have : prescribedMass (FibreOf sl) ((2 ^ d : ℕ) : ℝ) u v = 0 := by unfold prescribedMass; rw [if_neg hcond.1.symm, hsz]; simp
      linarith only [hcond.2, this]
    have hpc_nn : 0 ≤ projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v :=
      projCurve_nonneg _ _ Q_base Z_blk u v
    by_cases ht0 : t = 0
    · subst ht0
      have hsq0 : hsNormSq s ξ = 0 := by
        have h1 : hsNorm s ξ = 0 := le_antisymm hnorm_ξ (Real.sqrt_nonneg _)
        unfold hsNorm at h1
        exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp h1
      have hξ0 : ξ = 0 := funext fun m => by
        have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sq_nonneg (stdWeight s j.val)) (sq_nonneg (‖ξ j‖)))).mp hsq0 m (Finset.mem_univ m)
        have hw0 : (stdWeight s m.val) ^ 2 ≠ 0 := by
          unfold stdWeight; positivity
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left hw0))
      have hZ0 : Z_blk = 0 := by
        dsimp only [Z_blk]; rw [hξ0, chartTangent_zero]; ext p q; simp [asBlocks]
      have hA0 : measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v = 0 := by
        simp [hZ0, measA, projCoeff, hsInner, Joint.rows, Matrix.submatrix_zero]
      have hP0 : projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v = 0 := by
        have hpz : projTang (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk = 0 := by
          ext a b; simp [hZ0, projTang, projCoeff, hsInner, Joint.rows, Matrix.submatrix_zero]
        unfold projCurve Joint.rows; rw [hpz]; simp [Joint.mass, Joint.gram, Matrix.submatrix_zero]
      rw [hA0, hP0]; norm_num
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      let ξ₁ : HeadIdx4 h → ℂ := t⁻¹ • ξ
      have hξ₁_hc : IsHermCyclic h ξ₁ := ⟨fun m => by simp [ξ₁, hξ.1 m],
        fun m => by simp [ξ₁, Complex.real_smul, map_mul, hξ.2 m]⟩
      have hξ₁_norm : hsNorm s ξ₁ ≤ 1 := by
        have hsq : hsNormSq s ξ₁ = t⁻¹ ^ 2 * hsNormSq s ξ := by
          unfold hsNormSq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          change (stdWeight s m.val) ^ 2 * ‖t⁻¹ • ξ m‖ ^ 2 = t⁻¹ ^ 2 * ((stdWeight s m.val) ^ 2 * ‖ξ m‖ ^ 2)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow]; ring
        unfold hsNorm
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht_pos.le)]
        exact (inv_mul_le_one₀ ht_pos).mpr hnorm_ξ
      obtain ⟨hA1, hG1⟩ := hE ξ₁ hξ₁_hc hξ₁_norm
      let Z₁ := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base))
      have hZ_scale : Z_blk = t • Z₁ := by
        have hξ_eq : ξ = t • ξ₁ := funext fun m => by
          change ξ m = t • (t⁻¹ • ξ m); rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        dsimp only [Z_blk, Z₁]
        rw [show chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base) =
            t • chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base) by
          conv_lhs => rw [hξ_eq]; exact chartTangent_smul_real hl hJ₀ hJ perm t ξ₁ _]
        ext p q; simp [asBlocks]
      have hrow : Joint.rows Z_blk u v = (t : ℂ) • Joint.rows Z₁ u v := by
        rw [hZ_scale]; ext i j; simp [Joint.rows, Complex.real_smul]
      have hA_eq : measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v =
          (t : ℂ) * measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z₁ u v := by
        simp only [measA, projCoeff, if_pos hcond, hrow, hsInner_smul_right, mul_div_assoc]
      have hA_le : ‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖ ≤ A_star * t := by
        rw [hA_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_entry_le_schurMulCLM (E := FibreOf sl) _ hne_u hne_v).trans hA1) ht_pos.le
      have hG_eq : measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_blk Z_blk u v =
          t ^ 2 * measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z₁ Z₁ u v := by
        simp only [measGamma, if_pos hcond, hrow]
        have hin : hsInner ((t : ℂ) • Joint.rows Z₁ u v) ((t : ℂ) • Joint.rows Z₁ u v) =
            ((t ^ 2 : ℝ) : ℂ) * hsInner (Joint.rows Z₁ u v) (Joint.rows Z₁ u v) := by
          unfold hsInner
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.trace_smul, smul_eq_mul]; simp [sq]
        rw [hin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]
      have hG_le : projCurve (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v ≤ G_star * t ^ 2 := by
        rw [projCurve_eq_measGamma_sub_normSq _ hQcore Z_blk u v, hG_eq]
        have h1 : ‖(measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z₁ Z₁ u v : ℂ)‖ ≤ G_star :=
          (norm_entry_le_schurMulCLM (E := FibreOf sl) (fun a b => (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z₁ Z₁ a b : ℂ)) hne_u hne_v).trans hG1
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 : t ^ 2 * measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z₁ Z₁ u v ≤ G_star * t ^ 2 := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (sq_nonneg t)
        linarith only [h2, sq_nonneg (‖measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_blk u v‖)]
      exact (norm_inv_sqrt_one_sub_le _ hpc_nn).trans (add_le_add hA_le hG_le)
  · rw [if_neg hcond, _root_.sub_self, norm_zero]
    exact add_nonneg (mul_nonneg hA ht) (mul_nonneg hG (sq_nonneg t))

private theorem norm_prod4_sub_one_le {a₁ a₂ a₃ a₄ : ℂ} {ε : ℝ}
    (h₁ : ‖a₁‖ ≤ 2) (h₂ : ‖a₂‖ ≤ 2) (h₃ : ‖a₃‖ ≤ 2) (_h₄ : ‖a₄‖ ≤ 2)
    (d₁ : ‖a₁ - 1‖ ≤ ε) (d₂ : ‖a₂ - 1‖ ≤ ε) (d₃ : ‖a₃ - 1‖ ≤ ε) (d₄ : ‖a₄ - 1‖ ≤ ε) :
    ‖a₄ * (a₃ * (a₂ * a₁)) - 1‖ ≤ 32 * ε := by
  have hrew : a₄ * (a₃ * (a₂ * a₁)) - 1 =
      (a₄ - 1) * a₃ * a₂ * a₁ + (a₃ - 1) * a₂ * a₁ + (a₂ - 1) * a₁ + (a₁ - 1) := by ring
  rw [hrew]
  have t1 : ‖(a₄ - 1) * a₃ * a₂ * a₁‖ ≤ 8 * ε := by
    simp only [norm_mul]
    have hε : 0 ≤ ε := (norm_nonneg _).trans d₄
    calc ‖a₄ - 1‖ * ‖a₃‖ * ‖a₂‖ * ‖a₁‖ ≤ ε * 2 * 2 * 2 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul d₄ h₃ (norm_nonneg _) hε) h₂ (norm_nonneg _) (by positivity)) h₁ (norm_nonneg _) (by positivity)
      _ = 8 * ε := by ring
  have t2 : ‖(a₃ - 1) * a₂ * a₁‖ ≤ 4 * ε := by
    simp only [norm_mul]
    have hε : 0 ≤ ε := (norm_nonneg _).trans d₃
    calc ‖a₃ - 1‖ * ‖a₂‖ * ‖a₁‖ ≤ ε * 2 * 2 :=
          mul_le_mul (mul_le_mul d₃ h₂ (norm_nonneg _) hε) h₁ (norm_nonneg _) (by positivity)
      _ = 4 * ε := by ring
  have t3 : ‖(a₂ - 1) * a₁‖ ≤ 2 * ε := by
    rw [norm_mul]; have hε : 0 ≤ ε := (norm_nonneg _).trans d₂
    calc ‖a₂ - 1‖ * ‖a₁‖ ≤ ε * 2 := mul_le_mul d₂ h₁ (norm_nonneg _) hε
      _ = 2 * ε := by ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans d₁
  linarith only [norm_add_le ((a₄ - 1) * a₃ * a₂ * a₁ + (a₃ - 1) * a₂ * a₁ + (a₂ - 1) * a₁) (a₁ - 1),
    norm_add_le ((a₄ - 1) * a₃ * a₂ * a₁ + (a₃ - 1) * a₂ * a₁) ((a₂ - 1) * a₁),
    norm_add_le ((a₄ - 1) * a₃ * a₂ * a₁) ((a₃ - 1) * a₂ * a₁), t1, t2, t3, d₁, hε]

/-- **Main M4C.2 File 1 Bound:**
on any admitted sample with `chartEventE`, `hsNorm s ξ ≤ t ≤ r_s`, and `coarseArrayDiscrepancy ≤ 1`,
`pinchConnectedGamma` at `realizedEdges` equals `pinchLinearCentGamma` (all-linear, unit weights,
centroid cumulant `cumulantProdFlatCent`) up to `B_F * C_bd * (t + t^2 + ε_arr + J₀ * d₀^2)`,
with ZERO `J₀, K, h, D / n_*` amplification and NO global `β - 1` estimate. -/
theorem pinchConnectedGamma_sub_linearCent_le {lam : ℝ} (hl : 0 < lam)
    {C_p M_p : ℝ} (hCp : 0 < C_p) (hMp : 1 ≤ M_p)
    {d J₀ J h s : ℕ} (hd : 1 ≤ d) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    {A_star G_star C_dress t B_F : ℝ}
    (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hCd : 0 ≤ C_dress)
    (ht : 0 ≤ t) (ht_r : t ≤ chartFixedRadius A_star G_star) (hBF : 0 ≤ B_F)
    (perm : Equiv.Perm (Fin (2 ^ d))) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ)
    (hE : chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U₀)
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (hnorm_ξ : hsNorm s ξ ≤ t)
    (hdress : ∀ (a b c e : Fin J₀ × Fin J), ‖cellDressedTensor hl hJ ξ a b c e‖ ≤ C_dress * t)
    (m : List (Fin J₀) → ℂ)
    (hm_bd : ∀ b₁ b₂ b₃ b₄ : Bool,
      let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
      let D : ℝ := ((2 ^ d : ℕ) : ℝ)
      let p : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / D
      let ε_c := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
      (∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
        if DistinctCorners b₁ b₂ b₃ b₄ T then
          ∑ v, ∑ u, ∑ w, ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
            ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
              (D / (Joint.size (FibreOf sl v) + 1)) *
                ‖((krewerasBlocks T).map fun B =>
                    krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
                ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1) -
                  cumulantProdFlatCent hl hJ₀ T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1)‖
        else 0) ≤ C_p * ε_c ∧
      (∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
        if DistinctCorners b₁ b₂ b₃ b₄ T then
          ∑ v, ∑ u, ∑ w, ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
            ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
              (D / (Joint.size (FibreOf sl v) + 1)) *
                ‖((krewerasBlocks T).map fun B =>
                    krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) B).prod‖ *
                ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ i).1)‖
        else 0) ≤ M_p + C_p * ε_c)
    (F : ∀ v, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) v →
      ∀ u w, FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) u →
        FibreOf (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm) w → ℝ)
    (hF : ∀ v u w, |Joint.weightMean F v u w| ≤ B_F) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let D : ℝ := ((2 ^ d : ℕ) : ℝ)
    let p : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / D
    let E_r := realizedEdges hl hJ₀ hJ Mbar εH εOcc nBar Q₀ ξ perm U₀
    let ε_c := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
    let M_tot := M_p + C_p * ε_c
    let K_e := max 2 (4 * C_dress * chartFixedRadius A_star G_star)
    |pinchConnectedGamma hl hJ F D p m E_r - pinchLinearCentGamma hl hJ₀ F D p| ≤
      B_F * (15 * K_e ^ 3 * (4 * C_dress * t) * M_tot +
        32 * (A_star * t + G_star * t ^ 2) * M_tot + C_p * ε_c) := by
  intro sl D p E_r ε_c M_tot K_e
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.two_pow_pos d)
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U₀ Q₀
  let Z_blk := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base))
  let α := chartAlpha (FibreOf sl) D Q_base Z_blk
  let β := chartBeta (FibreOf sl) D Q_base Z_blk
  have hαβ : ∀ u v, ‖α u v‖ ≤ 2 ∧ ‖β u v‖ ≤ 1 := by
    intro u v
    have hA_r : ‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z_blk)‖ ≤
        A_star * chartFixedRadius A_star G_star := by
      -- Obtain directly via `norm_chartAlpha_chartBeta_le` after rescaling `ξ` to `r_s`
      let r_s := chartFixedRadius A_star G_star
      have hr_pos : 0 < r_s := chartFixedRadius_pos A_star G_star
      let ξ₁ := r_s⁻¹ • ξ
      have hξ₁_hc : IsHermCyclic h ξ₁ := ⟨fun j => by simp [ξ₁, hξ.1 j], fun j => by simp [ξ₁, Complex.real_smul, map_mul, hξ.2 j]⟩
      have hξ₁_n : hsNorm s ξ₁ ≤ 1 := by
        have hsq : hsNormSq s ξ₁ = r_s⁻¹ ^ 2 * hsNormSq s ξ := by
          unfold hsNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          change (stdWeight s j.val) ^ 2 * ‖r_s⁻¹ • ξ j‖ ^ 2 = r_s⁻¹ ^ 2 * ((stdWeight s j.val) ^ 2 * ‖ξ j‖ ^ 2)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]; ring
        unfold hsNorm; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]
        exact (inv_mul_le_one₀ hr_pos).mpr (hnorm_ξ.trans ht_r)
      have h1 := (hE ξ₁ hξ₁_hc hξ₁_n).1
      let Z₁ := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base))
      have hZ_sc : Z_blk = r_s • Z₁ := by
        have hξ_eq : ξ = r_s • ξ₁ := funext fun j => by
          change ξ j = r_s • (r_s⁻¹ • ξ j); rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        dsimp only [Z_blk, Z₁]
        rw [show chartTangent hl hJ₀ hJ perm ξ (unblocks sl Q_base) =
            r_s • chartTangent hl hJ₀ hJ perm ξ₁ (unblocks sl Q_base) by
          conv_lhs => rw [hξ_eq]; exact chartTangent_smul_real hl hJ₀ hJ perm r_s ξ₁ _]
        ext a b; simp [asBlocks]
      have hA_sc : schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z_blk) =
          r_s • schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z₁) := by
        ext M a b
        simp only [schurMulCLM_apply, schurMul, Matrix.of_apply, ContinuousLinearMap.smul_apply,
          Matrix.smul_apply, Complex.real_smul, measA, projCoeff, hZ_sc]
        split_ifs
        · have hrw : Joint.rows (r_s • Z₁) a.1 b.1 = (r_s : ℂ) • Joint.rows Z₁ a.1 b.1 := by
            ext i j; simp [Joint.rows, Complex.real_smul]
          rw [hrw, hsInner_smul_right]; ring
        · simp
      rw [hA_sc]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA hr_pos.le) fun M => ?_
      have hsm : (r_s • schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z₁)) M =
          (r_s : ℂ) • (schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z₁) M) := rfl
      rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc r_s * ‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z₁) M‖
          ≤ r_s * (‖schurMulCLM (E := FibreOf sl) (measA (FibreOf sl) D Q_base Z₁)‖ * ‖M‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ M) hr_pos.le
        _ ≤ r_s * (A_star * ‖M‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg M)) hr_pos.le
        _ = A_star * r_s * ‖M‖ := by ring
    exact norm_chartAlpha_chartBeta_le hA hG (by simpa [measA] using hA_r) u v
  have hα_sub : ∀ u v, ‖α u v - 1‖ ≤ A_star * t + G_star * t ^ 2 :=
    norm_chartAlpha_sub_one_le hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ hA hG ht perm U₀ hE hξ hnorm_ξ
  have hKe_nn : 0 ≤ K_e := le_trans zero_le_two (le_max_left _ _)
  have hεc_nn : 0 ≤ ε_c := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hMtot_nn : 0 ≤ M_tot := add_nonneg (by linarith only [hMp]) (mul_nonneg hCp.le hεc_nn)
  let cOf (b : Bool) := if b then β else α
  let zOf (b : Bool) : HeadIdx4 h → ℂ := if b then ξ else 0
  have he_bd : ∀ (b : Bool) (u v : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J),
      ‖edgeFactorWeight hl hJ b (cOf b) (zOf b) u v aux‖ ≤ if b then 4 * C_dress * t else 2 := by
    intro b u v aux; cases b
    · simpa [edgeFactorWeight, cOf] using (hαβ u v).1
    · simp only [edgeFactorWeight, cOf, zOf, ↓reduceIte, norm_mul, Complex.norm_ofNat]
      calc 4 * ‖β u v‖ * ‖cellDressedTensor hl hJ ξ u aux.1 aux.2 v‖
          ≤ 4 * 1 * (C_dress * t) := mul_le_mul (mul_le_mul_of_nonneg_left (hαβ u v).2 (by norm_num))
            (hdress u aux.1 aux.2 v) (norm_nonneg _) (by norm_num)
        _ = 4 * C_dress * t := by ring
  have he_le_Ke : ∀ (b : Bool) (u v : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J),
      ‖edgeFactorWeight hl hJ b (cOf b) (zOf b) u v aux‖ ≤ K_e := by
    intro b u v aux; refine (he_bd b u v aux).trans ?_; cases b
    · exact le_max_left _ _
    · exact (mul_le_mul_of_nonneg_left ht_r (mul_nonneg (by norm_num) hCd)).trans (le_max_right _ _)
  let block4 (b₁ b₂ b₃ b₄ : Bool) (v u w : Fin J₀ × Fin J) : ℂ :=
    ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (cOf b₄) (zOf b₄) v u aux₄ *
    ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (cOf b₃) (zOf b₃) u v aux₃ *
    ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (cOf b₂) (zOf b₂) v w aux₂ *
    ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (cOf b₁) (zOf b₁) w v aux₁ *
      geodesicWordMeanFlatProbPred p m (DistinctCorners b₁ b₂ b₃ b₄)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄)
  -- Bound any quadruple `(b₁, b₂, b₃, b₄)` containing at least one `true` by `K_e^3 * (4 * C_dress * t) * M_tot`.
  have hcubic_sum : ∀ b₁ b₂ b₃ b₄ : Bool,
      (b₁ = true ∨ b₂ = true ∨ b₃ = true ∨ b₄ = true) →
      ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * ‖block4 b₁ b₂ b₃ b₄ v u w‖ ≤
        K_e ^ 3 * (4 * C_dress * t) * M_tot := by
    intro b₁ b₂ b₃ b₄ hor
    have hw4 : ∀ v u w a₁ a₂ a₃ a₄,
        ‖edgeFactorWeight hl hJ b₄ (cOf b₄) (zOf b₄) v u a₄‖ *
        (‖edgeFactorWeight hl hJ b₃ (cOf b₃) (zOf b₃) u v a₃‖ *
        (‖edgeFactorWeight hl hJ b₂ (cOf b₂) (zOf b₂) v w a₂‖ *
         ‖edgeFactorWeight hl hJ b₁ (cOf b₁) (zOf b₁) w v a₁‖)) ≤
        K_e ^ 3 * (4 * C_dress * t) := by
      intro v u w a₁ a₂ a₃ a₄
      have e1 := he_le_Ke b₁ w v a₁; have e2 := he_le_Ke b₂ v w a₂
      have e3 := he_le_Ke b₃ u v a₃; have e4 := he_le_Ke b₄ v u a₄
      have hc4 : 0 ≤ 4 * C_dress * t := mul_nonneg (mul_nonneg (by norm_num) hCd) ht
      rcases hor with rfl | rfl | rfl | rfl
      · have s1 := he_bd true w v a₁; simp only [↓reduceIte] at s1
        calc _ ≤ K_e * (K_e * (K_e * (4 * C_dress * t))) := by gcongr
          _ = _ := by ring
      · have s2 := he_bd true v w a₂; simp only [↓reduceIte] at s2
        calc _ ≤ K_e * (K_e * ((4 * C_dress * t) * K_e)) := by gcongr
          _ = _ := by ring
      · have s3 := he_bd true u v a₃; simp only [↓reduceIte] at s3
        calc _ ≤ K_e * ((4 * C_dress * t) * (K_e * K_e)) := by gcongr
          _ = _ := by ring
      · have s4 := he_bd true v u a₄; simp only [↓reduceIte] at s4
        calc _ ≤ (4 * C_dress * t) * (K_e * (K_e * K_e)) := by gcongr
          _ = _ := by ring
    have hpt : ∀ v u w, ‖block4 b₁ b₂ b₃ b₄ v u w‖ ≤
        K_e ^ 3 * (4 * C_dress * t) *
          ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
              if DistinctCorners b₁ b₂ b₃ b₄ T then
                ‖((krewerasBlocks T).map fun B =>
                    krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄) B).prod‖ *
                ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄ i).1)‖
              else 0 := by
      intro v u w
      simp only [Finset.mul_sum]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a₄ _ => ?_
      rw [norm_mul]; refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a₃ _ => ?_
      rw [norm_mul]; refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun a₂ _ => ?_
      rw [norm_mul]; refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun a₁ _ => ?_
      rw [norm_mul]
      have hg : ‖geodesicWordMeanFlatProbPred p m (DistinctCorners b₁ b₂ b₃ b₄)
          (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄)‖ ≤
          ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
            if DistinctCorners b₁ b₂ b₃ b₄ T then
              ‖((krewerasBlocks T).map fun B =>
                  krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄) B).prod‖ *
              ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄ i).1)‖
            else 0 := by
        unfold geodesicWordMeanFlatProbPred
        refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun T _ => by
          split_ifs
          · rw [norm_mul, mul_comm]
          · simp
      have hkc4 : 0 ≤ K_e ^ 3 * (4 * C_dress * t) :=
        mul_nonneg (pow_nonneg hKe_nn 3) (mul_nonneg (mul_nonneg (by norm_num) hCd) ht)
      rw [show ‖edgeFactorWeight hl hJ b₄ (cOf b₄) (zOf b₄) v u a₄‖ *
            (‖edgeFactorWeight hl hJ b₃ (cOf b₃) (zOf b₃) u v a₃‖ *
            (‖edgeFactorWeight hl hJ b₂ (cOf b₂) (zOf b₂) v w a₂‖ *
            (‖edgeFactorWeight hl hJ b₁ (cOf b₁) (zOf b₁) w v a₁‖ *
              ‖geodesicWordMeanFlatProbPred p m (DistinctCorners b₁ b₂ b₃ b₄)
                (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄)‖))) =
          (‖edgeFactorWeight hl hJ b₄ (cOf b₄) (zOf b₄) v u a₄‖ *
            (‖edgeFactorWeight hl hJ b₃ (cOf b₃) (zOf b₃) u v a₃‖ *
            (‖edgeFactorWeight hl hJ b₂ (cOf b₂) (zOf b₂) v w a₂‖ *
             ‖edgeFactorWeight hl hJ b₁ (cOf b₁) (zOf b₁) w v a₁‖))) *
            ‖geodesicWordMeanFlatProbPred p m (DistinctCorners b₁ b₂ b₃ b₄)
              (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄)‖ by ring]
      exact (mul_le_mul (hw4 v u w a₁ a₂ a₃ a₄) hg (norm_nonneg _) hkc4).trans_eq
        (Finset.mul_sum _ _ _)
    calc _ ≤ ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * (K_e ^ 3 * (4 * C_dress * t) * _) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hpt v u w) (div_nonneg hD_pos.le (Nat.cast_add_one_pos _).le)
      _ = K_e ^ 3 * (4 * C_dress * t) *
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
              if DistinctCorners b₁ b₂ b₃ b₄ T then
                ∑ v, ∑ u, ∑ w, ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J,
                  ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
                    (D / (Joint.size (FibreOf sl v) + 1)) *
                      ‖((krewerasBlocks T).map fun B =>
                          krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄) B).prod‖ *
                      ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄ i).1)‖
              else 0 := by
          simp_rw [mul_left_comm (D / _), ← Finset.mul_sum]; congr 1
          simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← mul_assoc]
          simp only [← Finset.sum_filter]
          rw [show (∑ v, ∑ u, ∑ w, ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J,
              ∑ a₁ : EdgeAux b₁ J₀ J, ∑ T ∈ Finset.univ.filter (DistinctCorners b₁ b₂ b₃ b₄),
                D / (Joint.size (FibreOf sl v) + 1) *
                  ‖((krewerasBlocks T).map fun B =>
                      krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄) B).prod‖ *
                  ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄ i).1)‖) =
              ∑ T ∈ Finset.univ.filter (DistinctCorners b₁ b₂ b₃ b₄),
                ∑ v, ∑ u, ∑ w, ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J,
                  ∑ a₁ : EdgeAux b₁ J₀ J,
                    D / (Joint.size (FibreOf sl v) + 1) *
                      ‖((krewerasBlocks T).map fun B =>
                          krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄) B).prod‖ *
                      ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u a₁ a₂ a₃ a₄ i).1)‖ by
            conv_lhs => enter [2, v, 2, u, 2, w, 2, a₄, 2, a₃, 2, a₂]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v, 2, u, 2, w, 2, a₄, 2, a₃]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v, 2, u, 2, w, 2, a₄]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v, 2, u, 2, w]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v, 2, u]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]]
      _ ≤ K_e ^ 3 * (4 * C_dress * t) * M_tot :=
          mul_le_mul_of_nonneg_left (hm_bd b₁ b₂ b₃ b₄).2
            (mul_nonneg (pow_nonneg hKe_nn 3) (mul_nonneg (mul_nonneg (by norm_num) hCd) ht))
  -- All-linear term `(false, false, false, false)` vs unit-weight centroid sum:
  let cent0 (v u w : Fin J₀ × Fin J) : ℂ :=
    ∑ T : RootedCactus (fourEdgeLen false false false false + 1),
      if DistinctCorners false false false false T then
        cumulantProdFlatCent hl hJ₀ T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ false false false false v w v u () () () () ) B).prod
      else 0
  have hlin_sum : ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * ‖block4 false false false false v u w - cent0 v u w‖ ≤
      32 * (A_star * t + G_star * t ^ 2) * M_tot + C_p * ε_c := by
    have hpt : ∀ v u w, ‖block4 false false false false v u w - cent0 v u w‖ ≤
        32 * (A_star * t + G_star * t ^ 2) *
          ∑ T : RootedCactus (fourEdgeLen false false false false + 1),
            (if DistinctCorners false false false false T then
              ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ false false false false v w v u () () () ()) B).prod‖ *
              ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1)‖ else 0) +
        ∑ T : RootedCactus (fourEdgeLen false false false false + 1),
          (if DistinctCorners false false false false T then
            ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ false false false false v w v u () () () ()) B).prod‖ *
            ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1) -
              cumulantProdFlatCent hl hJ₀ T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1)‖ else 0) := by
      intro v u w
      have hb_eq : block4 false false false false v u w =
          (α v u * (α u v * (α v w * α w v))) *
            geodesicWordMeanFlatProbPred p m (DistinctCorners false false false false)
              (fourEdgeWord hJ false false false false v w v u () () () ()) := by
        have hpu : ∀ (g : EdgeAux false J₀ J → ℂ), (∑ x : EdgeAux false J₀ J, g x) = g () := fun g =>
          Fintype.sum_eq_single () fun x hx => absurd (by cases x; rfl) hx
        dsimp only [block4, cOf, Bool.false_eq_true, ↓reduceIte, edgeFactorWeight]
        rw [hpu, hpu, hpu, hpu]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      set g0 := geodesicWordMeanFlatProbPred p m (DistinctCorners false false false false)
        (fourEdgeWord hJ false false false false v w v u () () () ())
      rw [hb_eq, show (α v u * (α u v * (α v w * α w v))) * g0 - cent0 v u w =
          ((α v u * (α u v * (α v w * α w v))) - 1) * g0 + (g0 - cent0 v u w) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        have hd4 := norm_prod4_sub_one_le (hαβ w v).1 (hαβ v w).1 (hαβ u v).1 (hαβ v u).1
          (hα_sub w v) (hα_sub v w) (hα_sub u v) (hα_sub v u)
        have hg0 : ‖g0‖ ≤ ∑ T : RootedCactus (fourEdgeLen false false false false + 1),
            (if DistinctCorners false false false false T then
              ‖((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ false false false false v w v u () () () ()) B).prod‖ *
              ‖cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1)‖ else 0) := by
          dsimp only [g0, geodesicWordMeanFlatProbPred]
          refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun T _ => ?_
          split_ifs
          · rw [norm_mul, mul_comm]
          · simp
        have h32 : 0 ≤ 32 * (A_star * t + G_star * t ^ 2) :=
          mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hA ht) (mul_nonneg hG (sq_nonneg t)))
        exact mul_le_mul hd4 hg0 (norm_nonneg _) h32
      · rw [show g0 - cent0 v u w = ∑ T : RootedCactus (fourEdgeLen false false false false + 1),
            if DistinctCorners false false false false T then
              (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1) -
                cumulantProdFlatCent hl hJ₀ T (fun i => (fourEdgeWord hJ false false false false v w v u () () () () i).1)) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ false false false false v w v u () () () ()) B).prod
            else 0 by
          simp only [g0, geodesicWordMeanFlatProbPred, cent0, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun T _ => by
          split_ifs
          · rw [norm_mul, mul_comm]
          · simp
    calc _ ≤ ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * (32 * (A_star * t + G_star * t ^ 2) * _ + _) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hpt v u w) (div_nonneg hD_pos.le (Nat.cast_add_one_pos _).le)
      _ ≤ 32 * (A_star * t + G_star * t ^ 2) * M_tot + C_p * ε_c := by
          simp_rw [mul_add (D / _), Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · simp_rw [mul_left_comm (D / _), ← Finset.mul_sum]
            have h32 : 0 ≤ 32 * (A_star * t + G_star * t ^ 2) :=
              mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hA ht) (mul_nonneg hG (sq_nonneg t)))
            refine mul_le_mul_of_nonneg_left ?_ h32
            have h2 := (hm_bd false false false false).2
            have hpur : ∀ (g : EdgeAux false J₀ J → ℝ), (∑ x : EdgeAux false J₀ J, g x) = g () := fun g =>
              Fintype.sum_eq_single () fun x hx => absurd (by cases x; rfl) hx
            simp_rw [hpur] at h2
            refine (le_of_eq ?_).trans h2
            simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← mul_assoc]
            simp only [← Finset.sum_filter]
            conv_lhs => enter [2, v, 2, u]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          · have h1 := (hm_bd false false false false).1
            have hpur : ∀ (g : EdgeAux false J₀ J → ℝ), (∑ x : EdgeAux false J₀ J, g x) = g () := fun g =>
              Fintype.sum_eq_single () fun x hx => absurd (by cases x; rfl) hx
            simp_rw [hpur] at h1
            refine (le_of_eq ?_).trans h1
            simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← mul_assoc]
            simp only [← Finset.sum_filter]
            conv_lhs => enter [2, v, 2, u]; rw [Finset.sum_comm]
            conv_lhs => enter [2, v]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
  -- Combine the 16 terms (`1` linear + `15` with at least one cubic edge) with `|weightMean F| ≤ B_F`.
  have h16 : ∀ v u w, ‖fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w - cent0 v u w‖ ≤
      ‖block4 false false false false v u w - cent0 v u w‖ +
      ∑ bs : Bool × Bool × Bool × Bool, if bs = (false, false, false, false) then 0
        else ‖block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w‖ := by
    intro v u w
    have hexp : fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w =
        ∑ bs : Bool × Bool × Bool × Bool, block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w := by
      have hsum4 : ∀ g : Bool → Bool → Bool → Bool → ℂ,
          (((g false false false false + g false false false true) +
            (g false false true false + g false false true true)) +
           ((g false true false false + g false true false true) +
            (g false true true false + g false true true true))) +
          (((g true false false false + g true false false true) +
            (g true false true false + g true false true true)) +
           ((g true true false false + g true true false true) +
            (g true true true false + g true true true true))) =
          ∑ bs : Bool × Bool × Bool × Bool, g bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 := by
        intro g; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
      rw [← hsum4 (fun b₁ b₂ b₃ b₄ => block4 b₁ b₂ b₃ b₄ v u w)]
      simp only [fourEdgeFlatTriplePred, E_r, realizedEdges, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [hexp, ← Finset.add_sum_erase Finset.univ (fun bs : Bool × Bool × Bool × Bool => block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w)
      (Finset.mem_univ (false, false, false, false)), add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans_eq ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
  have hcent_eq : ∀ v u w, (cent0 v u w).re =
      ∑ T : RootedCactus 4,
        if DistinctCorners false false false false T then
          (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod).re
        else 0 := by
    intro v u w
    have hw_eq : fourEdgeWord hJ false false false false v w v u () () () () = ![v, u, v, w] := by
      funext i; fin_cases i <;> rfl
    dsimp only [cent0]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun T _ => by
      split_ifs
      · simp only [hw_eq]; rfl
      · exact Complex.zero_re
  unfold pinchConnectedGamma pinchLinearCentGamma
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have htrip : ∑ v, ∑ u, ∑ w, |if u ≠ v ∧ w ≠ v ∧ u ≠ w then
        Joint.weightMean F v u w * (D * (fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w).re) / (Joint.size (FibreOf sl v) + 1) -
        Joint.weightMean F v u w * (D * (cent0 v u w).re) / (Joint.size (FibreOf sl v) + 1) else 0| ≤
      B_F * ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) *
        ‖fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w - cent0 v u w‖ := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    have hdn : 0 ≤ D / (Joint.size (FibreOf sl v) + 1) :=
      div_nonneg hD_pos.le (Nat.cast_add_one_pos (Fintype.card (FibreOf sl v))).le
    split_ifs
    · rw [show Joint.weightMean F v u w * (D * (fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w).re) / (Joint.size (FibreOf sl v) + 1) -
          Joint.weightMean F v u w * (D * (cent0 v u w).re) / (Joint.size (FibreOf sl v) + 1) =
          Joint.weightMean F v u w * ((D / (Joint.size (FibreOf sl v) + 1)) *
            (fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w - cent0 v u w).re) by
          rw [Complex.sub_re]; ring, abs_mul, abs_mul, abs_of_nonneg hdn]
      exact mul_le_mul (hF v u w)
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hdn)
        (mul_nonneg hdn (abs_nonneg _)) hBF
    · rw [abs_zero]
      exact mul_nonneg hBF (mul_nonneg hdn (norm_nonneg _))
  refine (Finset.sum_le_sum fun v _ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun u _ => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun w _ => ?_
      rw [← hcent_eq v u w]
      split_ifs
      · exact le_rfl
      · rw [_root_.sub_self]).trans (htrip.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hBF
  have h15 : ∑ bs : Bool × Bool × Bool × Bool,
      (if bs = (false, false, false, false) then (0 : ℝ)
        else ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) *
          ‖block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w‖) ≤
      15 * K_e ^ 3 * (4 * C_dress * t) * M_tot := by
    have hcard15 : ∑ bs : Bool × Bool × Bool × Bool,
        (if bs = (false, false, false, false) then (0 : ℝ) else K_e ^ 3 * (4 * C_dress * t) * M_tot) =
        15 * K_e ^ 3 * (4 * C_dress * t) * M_tot := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq, Bool.true_eq_false,
        and_false, false_and, and_self, ↓reduceIte]; ring
    rw [← hcard15]
    refine Finset.sum_le_sum fun ⟨b₁, b₂, b₃, b₄⟩ _ => ?_
    split_ifs with hbs
    · exact le_rfl
    · refine hcubic_sum b₁ b₂ b₃ b₄ (by revert hbs; decide +revert)
  calc ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) *
        ‖fourEdgeFlatTriplePred hl hJ p m DistinctCorners E_r E_r E_r E_r v u w - cent0 v u w‖
      ≤ ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) *
          (‖block4 false false false false v u w - cent0 v u w‖ +
            ∑ bs : Bool × Bool × Bool × Bool, if bs = (false, false, false, false) then 0
              else ‖block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w‖) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (h16 v u w) (div_nonneg hD_pos.le (Nat.cast_add_one_pos _).le)
    _ = (∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * ‖block4 false false false false v u w - cent0 v u w‖) +
          ∑ bs : Bool × Bool × Bool × Bool,
            if bs = (false, false, false, false) then 0
            else ∑ v, ∑ u, ∑ w, (D / (Joint.size (FibreOf sl v) + 1)) * ‖block4 bs.1 bs.2.1 bs.2.2.1 bs.2.2.2 v u w‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]; congr 1
        conv_lhs => enter [2, v, 2, u]; rw [Finset.sum_comm]
        conv_lhs => enter [2, v]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun bs _ => by split_ifs <;> simp
    _ ≤ (32 * (A_star * t + G_star * t ^ 2) * M_tot + C_p * ε_c) + 15 * K_e ^ 3 * (4 * C_dress * t) * M_tot :=
        add_le_add hlin_sum h15
    _ = 15 * K_e ^ 3 * (4 * C_dress * t) * M_tot + 32 * (A_star * t + G_star * t ^ 2) * M_tot + C_p * ε_c := by ring

end ChartRemoval

end SixBirdsBH.Replica.Gravitational.WallChart

