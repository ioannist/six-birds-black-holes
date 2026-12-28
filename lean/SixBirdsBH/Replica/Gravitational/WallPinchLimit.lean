import SixBirdsBH.Replica.Gravitational.WallPinchBound
import SixBirdsBH.Replica.Gravitational.WallPinchTransport

/-!
# M4C.2 File 3: All-Linear Identification, Collision/Denominator Prices & Native Limit (`WallPinchLimit`)

1. `distinctCorners_fin4_iff`: on `RootedCactus 4`, `DistinctCorners false false false false T`
   holds iff `T = singleBlockCactus 3` (the unique single-block cactus, whose 4 Kreweras blocks are
   singletons).
2. `pinchLinearCent_inner_eq`: evaluates the inner sum of `pinchLinearCentGamma` at `(v, u, w)` to
   `nativeQCumulantDensity hl ![c u.1, c v.1, c w.1, c v.1] * (p v * p u * p v * p w)` via
   `nativeQCumulantDensity_cyc`.
3. `empProb_sq_sum_le_inv_J` and `empProb_div_succ_sum_le`: bounds the 3 excluded collision strata
   by `3 / J` (using `WallFactoryCells.card_new_marginal`) and the denominator replacement
   `n_v / (n_v + 1) → 1` by `K / D`.
4. `pinchLinearCentGamma_sub_rankRatio_le`: bridges `pinchLinearCentGamma` directly to
   `pinchRankNum / sample Y (thermal p lam)` with explicit error `(A * L / m) * M₄ * (K / D + 3 / J)`.
5. `pinchNativeConst` and `pinchQuadRatio_tendsto_nativeConst`: proves that the deterministic
   centroid quadrature ratio `pinchQuadNum / pinchQuadDen` converges to `pinchNativeConst hl p`
   as `J₀ → ∞` for every smooth tag pair `p` (no support restriction).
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
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 800000

section SingleBlockFin4

private theorem rightSpineSet_node {m : ℕ} (V : Finset (Fin (m + 1)))
    (h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) :
    rightSpineSet (RootedCactus.node V h0 children) =
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩
      if 0 < gapLen V sLast then insert ⟨0, Nat.succ_pos m⟩ ((rightSpineSet (children sLast)).image (gapEmbed V sLast))
      else {⟨0, Nat.succ_pos m⟩} := by
  cases V using Finset.induction with
  | empty => exact absurd h0 (Finset.notMem_empty _)
  | insert _ _ _ => rfl

private theorem zero_mem_rightSpineSet_aux :
    ∀ {m : ℕ} (T : RootedCactus (m + 1)), (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ rightSpineSet T
  | _, RootedCactus.node V h0 children => by
    rw [rightSpineSet_node V h0 children]
    dsimp only
    split_ifs
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_singleton_self _

private theorem zero_mem_rightSpineSet_pos {k : ℕ} (hk : 0 < k) (T : RootedCactus k) :
    (⟨0, hk⟩ : Fin k) ∈ rightSpineSet T := by
  cases k with
  | zero => omega
  | succ m => exact zero_mem_rightSpineSet_aux T

private theorem outerIdx_univ_val {k : ℕ} (s : Fin (Finset.univ : Finset (Fin (k + 1))).card) :
    (outerIdx (Finset.univ : Finset (Fin (k + 1))) s).val = s.val := by
  exact outerIdx_univ s

/-- On `RootedCactus 4`, `singleBlockCactus 3` is the unique cactus with `DistinctCorners false false false false`. -/
theorem distinctCorners_fin4_iff (T : RootedCactus 4) :
    DistinctCorners false false false false T ↔ T = singleBlockCactus 3 := by
  have hall_single : ∀ B ∈ krewerasBlocks (singleBlockCactus 3), B.card = 1 := by
    intro B hB
    unfold krewerasBlocks at hB
    rcases List.mem_append.mp hB with hc | hr
    · unfold krewerasBlocksCore singleBlockCactus at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨s, _, hs⟩
        split_ifs at hs with hlt hg
        · have := gapLen_univ (k := 3) s; omega
        · simp only [List.mem_singleton] at hs; rw [hs, Finset.card_singleton]
        · simp at hs
      · split_ifs at h2 with hg
        · exfalso; have := gapLen_univ (k := 3) ⟨(Finset.univ : Finset (Fin 4)).card - 1, by simp⟩; omega
        · simp at h2
    · simp only [List.mem_singleton] at hr
      rw [hr]
      unfold singleBlockCactus
      rw [rightSpineSet_node]
      dsimp only
      split_ifs with hg
      · exfalso; have := gapLen_univ (k := 3) ⟨(Finset.univ : Finset (Fin 4)).card - 1, by simp⟩; omega
      · exact Finset.card_singleton _
  constructor
  · intro hD
    have hnot : ∀ i j : Fin 4, i ≠ j → ¬ SameKreweras T i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true]
      · exact hD.1
      · exact hD.2.1
      · exact hD.2.2.1
      · exact fun ⟨B, hB, h1, h0⟩ => hD.1 ⟨B, hB, h0, h1⟩
      · exact hD.2.2.2.1
      · exact hD.2.2.2.2.1
      · exact fun ⟨B, hB, h2, h0⟩ => hD.2.1 ⟨B, hB, h0, h2⟩
      · exact fun ⟨B, hB, h2, h1⟩ => hD.2.2.2.1 ⟨B, hB, h1, h2⟩
      · exact hD.2.2.2.2.2
      · exact fun ⟨B, hB, h3, h0⟩ => hD.2.2.1 ⟨B, hB, h0, h3⟩
      · exact fun ⟨B, hB, h3, h1⟩ => hD.2.2.2.2.1 ⟨B, hB, h1, h3⟩
      · exact fun ⟨B, hB, h3, h2⟩ => hD.2.2.2.2.2 ⟨B, hB, h2, h3⟩
    cases T with
    | node V h0 children =>
      have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      have hgap0 : ∀ s : Fin V.card, gapLen V s = 0 := by
        intro s
        by_contra hne0
        have hpos : 0 < gapLen V s := Nat.pos_of_ne_zero hne0
        let g₀ : Fin 4 := gapEmbed V s ⟨0, hpos⟩
        have hg₀_mem : g₀ ∈ (rightSpineSet (children s)).image (gapEmbed V s) :=
          Finset.mem_image.mpr ⟨⟨0, hpos⟩, zero_mem_rightSpineSet_pos hpos (children s), rfl⟩
        by_cases hlt : s.val + 1 < V.card
        · let idxR : Fin 4 := outerIdx V ⟨s.val + 1, hlt⟩
          let B : Finset (Fin 4) := (rightSpineSet (children s)).image (gapEmbed V s) ∪ {idxR}
          have hs_mem : s ∈ (List.finRange V.card).erase sLast := by
            rw [List.mem_erase_of_ne (fun he => by have := congrArg Fin.val he; dsimp only [sLast] at this; omega)]
            exact List.mem_finRange s
          have hB_mem : B ∈ krewerasBlocks (RootedCactus.node V h0 children) := by
            unfold krewerasBlocks
            refine List.mem_append_left _ (List.mem_append_left _ ?_)
            refine List.mem_flatMap.mpr ⟨s, hs_mem, ?_⟩
            simp only [hlt, ↓reduceDIte, hpos, ↓reduceIte, List.mem_append, List.mem_singleton]
            exact Or.inr rfl
          have hne_gi : g₀ ≠ idxR := by
            intro he
            have hv : g₀.val = idxR.val := congrArg Fin.val he
            have hlt_v : g₀.val < idxR.val := by
              change (outerIdx V s).val + 1 + 0 < (outerIdx V ⟨s.val + 1, hlt⟩).val
              have hgl : 0 < (outerIdx V ⟨s.val + 1, hlt⟩).val - ((outerIdx V s).val + 1) := by
                simp only [gapLen, gapStart, gapEnd, hlt, ↓reduceDIte] at hpos; omega
              omega
            omega
          exact hnot g₀ idxR hne_gi ⟨B, hB_mem, Finset.mem_union_left _ hg₀_mem, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
        · have hs_eq : s = sLast := Fin.ext (by have := s.isLt; dsimp only [sLast]; omega)
          subst hs_eq
          have hB_mem : rightSpineSet (RootedCactus.node V h0 children) ∈
              krewerasBlocks (RootedCactus.node V h0 children) :=
            List.mem_append_right _ (List.mem_singleton_self _)
          have hne_0g : (0 : Fin 4) ≠ g₀ := by
            intro he
            have hv : (0 : Fin 4).val = g₀.val := congrArg Fin.val he
            change 0 = (outerIdx V sLast).val + 1 + 0 at hv
            omega
          have h0_in : (0 : Fin 4) ∈ rightSpineSet (RootedCactus.node V h0 children) := by
            rw [rightSpineSet_node V h0 children]; dsimp only
            rw [if_pos (show 0 < gapLen V sLast from hpos)]; exact Finset.mem_insert_self _ _
          have hg_in : g₀ ∈ rightSpineSet (RootedCactus.node V h0 children) := by
            rw [rightSpineSet_node V h0 children]; dsimp only
            rw [if_pos (show 0 < gapLen V sLast from hpos)]; exact Finset.mem_insert_of_mem hg₀_mem
          exact hnot 0 g₀ hne_0g ⟨_, hB_mem, h0_in, hg_in⟩
      have hV_univ : V = Finset.univ := by
        have hstep : ∀ s : Fin V.card, (outerIdx V s).val = s.val := by
          intro ⟨m, hm⟩
          induction m with
          | zero =>
            have h0v : outerIdx V ⟨0, hm⟩ ∈ V := Finset.orderEmbOfFin_mem V rfl _
            have hle : outerIdx V ⟨0, hm⟩ ≤ 0 := by
              have hex : ∃ r : Fin V.card, outerIdx V r = 0 := by
                change (0 : Fin 4) ∈ Set.range (V.orderEmbOfFin rfl)
                rw [Finset.range_orderEmbOfFin]; exact h0
              obtain ⟨r, hr⟩ := hex
              calc outerIdx V ⟨0, hm⟩ ≤ outerIdx V r := (outerIdx_strictMono V).monotone (Nat.zero_le _)
                _ = 0 := hr
            exact Nat.eq_zero_of_le_zero hle
          | succ m ih =>
            have hm' : m < V.card := Nat.lt_of_succ_lt hm
            have hgm := hgap0 ⟨m, hm'⟩
            have hgl : (outerIdx V ⟨m + 1, hm⟩).val - ((outerIdx V ⟨m, hm'⟩).val + 1) = 0 := by
              simpa [gapLen, gapStart, gapEnd, hm] using hgm
            have hsm : (outerIdx V ⟨m, hm'⟩).val < (outerIdx V ⟨m + 1, hm⟩).val :=
              outerIdx_strictMono V (show (⟨m, hm'⟩ : Fin V.card) < ⟨m + 1, hm⟩ by exact Nat.lt_succ_self m)
            have hle := Nat.sub_eq_zero_iff_le.mp hgl
            have hlt_n : (outerIdx V ⟨m, hm'⟩).val < (outerIdx V ⟨m + 1, hm⟩).val := hsm
            have hm_eq : (outerIdx V ⟨m, hm'⟩).val = m := ih hm'
            exact show (outerIdx V ⟨m + 1, hm⟩).val = m + 1 by omega
        have hlast := hgap0 sLast
        have hgl : 4 - ((outerIdx V sLast).val + 1) = 0 := by
          have hnlt : ¬ (sLast.val + 1 < V.card) := by dsimp only [sLast]; omega
          simp only [gapLen, gapStart, gapEnd, hnlt, ↓reduceDIte] at hlast; omega
        have hv4 : V.card = 4 := by
          have hs_eq : (outerIdx V sLast).val = V.card - 1 := hstep sLast
          have hle4 : V.card ≤ 4 := by simpa using Finset.card_le_univ V
          omega
        exact Finset.eq_univ_of_card V (by simpa using hv4)
      subst hV_univ
      unfold singleBlockCactus
      congr 1
      funext s
      have he : ∀ (n : ℕ) (hn : n = 0) (c : RootedCactus n), c = cast (by rw [hn]) RootedCactus.empty := by
        intro n hn c; subst hn; cases c; rfl
      exact he _ (gapLen_univ s) (children s)
  · rintro rfl
    have hneq : ∀ {i j : Fin 4}, i ≠ j → ¬ SameKreweras (singleBlockCactus 3) i j := by
      rintro i j hij ⟨B, hB, hi, hj⟩
      exact hij (Finset.card_le_one.mp (hall_single B hB).le i hi j hj)
    exact ⟨hneq (by decide), hneq (by decide), hneq (by decide),
      hneq (by decide), hneq (by decide), hneq (by decide)⟩

/-- Exact evaluation of the inner all-linear 4-cactus sum at `(v, u, w)` using cyclicity of `c_4^Q`. -/
theorem pinchLinearCent_inner_eq {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀)
    (p : Fin J₀ × Fin J → ℝ) (v u w : Fin J₀ × Fin J) :
    (∑ T : RootedCactus 4,
      if DistinctCorners false false false false T then
        (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod).re
      else 0) =
    nativeQCumulantDensity hl
      ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1,
        coarseCentroid hl hJ₀ w.1, coarseCentroid hl hJ₀ v.1] *
      (p v * p u * p v * p w) := by
  have hite : ∀ T : RootedCactus 4,
      (if DistinctCorners false false false false T then
        (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod).re
      else 0) =
      if T = singleBlockCactus 3 then
        (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod).re
      else 0 := fun T => if_congr (distinctCorners_fin4_iff T) rfl rfl
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcbs : cactusBlockSet (singleBlockCactus 3) = {Finset.univ} := by
    have hbi : (Finset.univ.biUnion fun s : Fin (Finset.univ : Finset (Fin 4)).card =>
        if 0 < gapLen (Finset.univ : Finset (Fin 4)) s then
          (cactusBlockSet (cast (by rw [gapLen_univ s]) RootedCactus.empty)).image (Finset.image (gapEmbed Finset.univ s))
        else ∅) = ∅ := by
      ext B; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
      intro s; rw [if_neg (by have := gapLen_univ (k := 3) s; omega)]; exact Finset.notMem_empty B
    have heq : cactusBlockSet (singleBlockCactus 3) = insert Finset.univ (Finset.univ.biUnion fun s : Fin (Finset.univ : Finset (Fin 4)).card =>
        if 0 < gapLen (Finset.univ : Finset (Fin 4)) s then
          (cactusBlockSet (cast (by rw [gapLen_univ s]) RootedCactus.empty)).image (Finset.image (gapEmbed Finset.univ s))
        else ∅) := rfl
    simp only [heq, hbi]; rfl
  have hcum : cumulantProdFlatCent hl hJ₀ (singleBlockCactus 3)
      (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) =
      ((nativeQCumulantDensity hl
        ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1,
          coarseCentroid hl hJ₀ w.1, coarseCentroid hl hJ₀ v.1] : ℝ) : ℂ) := by
    unfold cumulantProdFlatCent
    rw [hcbs, Finset.prod_singleton]
    have hcard4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    unfold blockCumulantFlatCent nativeCumulantCentroid
    simp only [hcard4, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
    congr 1
    have harg : (fun j : Fin (Finset.univ : Finset (Fin 4)).card =>
        coarseCentroid hl hJ₀ (outerBlockLabels Finset.univ (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) j)) ∘
        Fin.cast hcard4.symm =
        ![coarseCentroid hl hJ₀ v.1, coarseCentroid hl hJ₀ u.1,
          coarseCentroid hl hJ₀ v.1, coarseCentroid hl hJ₀ w.1] := by
      funext i
      simp only [Function.comp_apply, outerBlockLabels]
      have ho : outerIdx (Finset.univ : Finset (Fin 4)) (Fin.cast hcard4.symm i) = i := by
        apply Fin.ext; simpa using outerIdx_univ_val (Fin.cast hcard4.symm i)
      rw [ho]; fin_cases i <;> rfl
    have hcast : ∀ {n m : ℕ} (hnm : n = m) (xs : Fin n → ℝ) (ys : Fin m → ℝ),
        (∀ i : Fin m, xs (Fin.cast hnm.symm i) = ys i) →
        nativeQCumulantDensity hl xs = nativeQCumulantDensity hl ys := by
      intro n m hnm xs ys h; subst hnm; exact congrArg _ (funext h)
    refine (hcast hcard4 _ _ (fun i => congrFun harg i)).trans ?_
    have hcyc := nativeQCumulantDensity_cyc hl
      ![coarseCentroid hl hJ₀ v.1, coarseCentroid hl hJ₀ u.1,
        coarseCentroid hl hJ₀ v.1, coarseCentroid hl hJ₀ w.1]
    rw [← hcyc]
    congr 1; funext i; fin_cases i <;> rfl
  have hkrew : ((krewerasBlocks (singleBlockCactus 3)).map fun B => krewerasBlockWeight p ![v, u, v, w] B).prod =
      ((p v * p u * p v * p w : ℝ) : ℂ) := by
    have hlen : krewLen (singleBlockCactus 3) = 4 := by
      have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      have hinj : Function.Injective (krewIdx (singleBlockCactus 3)) := fun i j hij => by
        by_contra hne
        exact (by
          have hD := (distinctCorners_fin4_iff (singleBlockCactus 3)).mpr rfl
          have hs := (krewIdx_eq_iff (singleBlockCactus 3) i j).mp hij
          fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
          · exact hD.1 hs
          · exact hD.2.1 hs
          · exact hD.2.2.1 hs
          · exact hD.1 (let ⟨B, hB, h1, h0⟩ := hs; ⟨B, hB, h0, h1⟩)
          · exact hD.2.2.2.1 hs
          · exact hD.2.2.2.2.1 hs
          · exact hD.2.1 (let ⟨B, hB, h2, h0⟩ := hs; ⟨B, hB, h0, h2⟩)
          · exact hD.2.2.2.1 (let ⟨B, hB, h2, h1⟩ := hs; ⟨B, hB, h1, h2⟩)
          · exact hD.2.2.2.2.2 hs
          · exact hD.2.2.1 (let ⟨B, hB, h3, h0⟩ := hs; ⟨B, hB, h0, h3⟩)
          · exact hD.2.2.2.2.1 (let ⟨B, hB, h3, h1⟩ := hs; ⟨B, hB, h1, h3⟩)
          · exact hD.2.2.2.2.2 (let ⟨B, hB, h3, h2⟩ := hs; ⟨B, hB, h2, h3⟩))
      exact le_antisymm (krewLen_le _) (by simpa using Fintype.card_le_of_injective _ hinj)
    have hbij : Function.Bijective (krewIdx (singleBlockCactus 3)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => ?_, by simp [hlen]⟩
      by_contra hne
      have hD := (distinctCorners_fin4_iff (singleBlockCactus 3)).mpr rfl
      have hs := (krewIdx_eq_iff (singleBlockCactus 3) i j).mp hij
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
      · exact hD.1 hs
      · exact hD.2.1 hs
      · exact hD.2.2.1 hs
      · exact hD.1 (let ⟨B, hB, h1, h0⟩ := hs; ⟨B, hB, h0, h1⟩)
      · exact hD.2.2.2.1 hs
      · exact hD.2.2.2.2.1 hs
      · exact hD.2.1 (let ⟨B, hB, h2, h0⟩ := hs; ⟨B, hB, h0, h2⟩)
      · exact hD.2.2.2.1 (let ⟨B, hB, h2, h1⟩ := hs; ⟨B, hB, h1, h2⟩)
      · exact hD.2.2.2.2.2 hs
      · exact hD.2.2.1 (let ⟨B, hB, h3, h0⟩ := hs; ⟨B, hB, h0, h3⟩)
      · exact hD.2.2.2.2.1 (let ⟨B, hB, h3, h1⟩ := hs; ⟨B, hB, h1, h3⟩)
      · exact hD.2.2.2.2.2 (let ⟨B, hB, h3, h2⟩ := hs; ⟨B, hB, h2, h3⟩)
    let e := Equiv.ofBijective (krewIdx (singleBlockCactus 3)) hbij
    have hcomp : (![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) = (![v, u, v, w] ∘ e.symm) ∘ krewIdx (singleBlockCactus 3) := by
      funext i; exact congrArg _ (e.symm_apply_apply i).symm
    conv_lhs => rw [hcomp]
    rw [krewerasWeight_prod_comp_krewIdx]
    have hpe : (∏ c : Fin (krewLen (singleBlockCactus 3)), ((p ((![v, u, v, w] ∘ e.symm) c) : ℝ) : ℂ)) =
        ∏ i : Fin 4, ((p (![v, u, v, w] i) : ℝ) : ℂ) :=
      Fintype.prod_equiv e.symm _ _ fun _ => rfl
    rw [hpe, Fin.prod_univ_four]
    push_cast; simp [mul_assoc]
  rw [hcum, hkrew, ← Complex.ofReal_mul, Complex.ofReal_re]

end SingleBlockFin4

section CollisionAndDenominator

theorem empProb_sum_eq_one {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    ∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u) / (D : ℝ) = 1 := by
  intro sl
  rw [← Finset.sum_div]
  have h : (∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u)) = (D : ℝ) := by
    unfold Joint.size; rw [← Nat.cast_sum, card_fibreOf_sum sl]
  rw [h, div_self (Nat.cast_ne_zero.mpr hD.ne')]

/-- Collision bound `∑_u p_u^2 ≤ 1 / J` from the exact new marginal `card_new_marginal`. -/
theorem empProb_sq_sum_le_inv_J {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    ∑ u : Fin J₀ × Fin J, (Joint.size (FibreOf sl u) / (D : ℝ)) ^ 2 ≤ (J : ℝ)⁻¹ := by
  intro sl
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hJp : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  let p : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / (D : ℝ)
  have hnew : ∀ b : Fin J, ∑ a : Fin J₀, p (a, b) = (J : ℝ)⁻¹ := by
    intro b
    dsimp only [p, Joint.size]
    rw [← Finset.sum_div, ← Nat.cast_sum, card_new_marginal hD hJ₀ hJ hJ₀D hJD perm b,
      Nat.cast_div hJD hJp.ne']
    field_simp [hDp.ne']
  rw [Fintype.sum_prod_type_right]
  calc ∑ b : Fin J, ∑ a : Fin J₀, (p (a, b)) ^ 2
      ≤ ∑ b : Fin J, (∑ a : Fin J₀, p (a, b)) ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_sq_le_sq_sum_of_nonneg fun a _ =>
          div_nonneg (Nat.cast_nonneg _) hDp.le
    _ = ∑ _b : Fin J, ((J : ℝ)⁻¹) ^ 2 := Finset.sum_congr rfl fun b _ => by rw [hnew b]
    _ = (J : ℝ) * ((J : ℝ)⁻¹) ^ 2 := by simp
    _ = (J : ℝ)⁻¹ := by field_simp [hJp.ne']

/-- Denominator replacement bound `∑_v p_v / (n_v + 1) ≤ (J₀ * J) / D`. -/
theorem empProb_div_succ_sum_le {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    ∑ v : Fin J₀ × Fin J, (Joint.size (FibreOf sl v) / (D : ℝ)) / (Joint.size (FibreOf sl v) + 1) ≤
      ((J₀ : ℝ) * (J : ℝ)) / (D : ℝ) := by
  intro sl
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  calc ∑ v : Fin J₀ × Fin J, (Joint.size (FibreOf sl v) / (D : ℝ)) / (Joint.size (FibreOf sl v) + 1)
      ≤ ∑ _v : Fin J₀ × Fin J, (1 / (D : ℝ)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hn1 : (0 : ℝ) < Joint.size (FibreOf sl v) + 1 := Nat.cast_add_one_pos _
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right
          ((div_le_one hn1).mpr (le_add_of_nonneg_right zero_le_one)) hDp.le
    _ = ((J₀ : ℝ) * (J : ℝ)) / (D : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-- Bridges `pinchLinearCentGamma` at `chartTriple` to `pinchRankNum / sample Y (thermal p lam)`,
paying exactly `K / D` for `n_v / (n_v + 1) → 1` and `3 / J` for the 3 excluded collision strata. -/
theorem pinchLinearCentGamma_sub_rankRatio_le {lam : ℝ} (hl : 0 < lam)
    {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) (p : Tags) {A L m M₄ : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hm : 0 < m) (hM₄ : 0 ≤ M₄)
    (hth : ∀ x, |x| ≤ chamber lam → m ≤ thermal p lam x)
    (hw : ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam →
      |incoming p lam y x| ≤ A ∧ |outgoing p lam y x| ≤ L)
    (hc4 : ∀ xs : Fin 4 → ℝ, (∀ i, xs i ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      |nativeQCumulantDensity hl xs| ≤ M₄)
    (Y : Fin D → ℝ) (hY : ∀ i, |Y i| ≤ chamber lam) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let p_emp : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u) / (D : ℝ)
    let F := chartTriple Y p (rankEquiv sl) lam
    |pinchLinearCentGamma hl hJ₀ F (D : ℝ) p_emp -
      pinchRankNum hl hJ₀ p Y (fun i => (sl i).1) / sample Y (thermal p lam)| ≤
      (A * L / m) * M₄ * (((J₀ : ℝ) * (J : ℝ)) / (D : ℝ) + 3 * (J : ℝ)⁻¹) := by
  intro sl p_emp F
  have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hden_ge : m ≤ sample Y (thermal p lam) := sample_cap hD hY hth
  have hden_pos : 0 < sample Y (thermal p lam) := hm.trans_le hden_ge
  let B_F : ℝ := A * L / m
  have hBF_nn : 0 ≤ B_F := div_nonneg (mul_nonneg hA hL) hm.le
  have hF_bd : ∀ v j u w i k, |F v j u w i k| ≤ B_F := by
    intro v j u w i k
    dsimp only [F]
    rw [triple_weight, abs_mul, abs_mul, abs_inv, abs_of_pos hden_pos, ← div_eq_mul_inv]
    exact div_le_div₀ (mul_nonneg hA hL)
      (mul_le_mul (hw _ (hY _) _ (hY _)).1 (hw _ (hY _) _ (hY _)).2 (abs_nonneg _) hA)
      hm hden_ge
  have hwm_bd : ∀ v u w, |Joint.weightMean F v u w| ≤ B_F := by
    intro v u w
    unfold Joint.weightMean
    by_cases h0 : Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w) = 0
    · rw [h0, div_zero, abs_zero]; exact hBF_nn
    · have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w) :=
        lt_of_le_of_ne (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ j, ∑ i, ∑ k, F v j u w i k|
          ≤ ∑ _j : FibreOf sl v, ∑ _i : FibreOf sl u, ∑ _k : FibreOf sl w, B_F :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => hF_bd v j u w i k
        _ = B_F * (Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w)) := by
            unfold Joint.size; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let c4 (v u w : Fin J₀ × Fin J) : ℝ :=
    nativeQCumulantDensity hl
      ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1,
        coarseCentroid hl hJ₀ w.1, coarseCentroid hl hJ₀ v.1]
  have hc4_bd : ∀ v u w, |c4 v u w| ≤ M₄ := fun v u w =>
    hc4 _ (fun r => by fin_cases r <;> exact coarseCentroid_mem hl hJ₀ _)
  have hfull_eq : ∑ v, ∑ u, ∑ w, Joint.weightMean F v u w * (p_emp v * p_emp u * p_emp w) * c4 v u w =
      pinchRankNum hl hJ₀ p Y (fun i => (sl i).1) / sample Y (thermal p lam) := by
    rw [empProb_mul_weightMean_eq_rankSum hD sl F c4, pinchRankNum, Finset.sum_comm]
    have hpt : ∀ i j k : Fin D,
        F (sl j) ⟨j, rfl⟩ (sl i) (sl k) ⟨i, rfl⟩ ⟨k, rfl⟩ * c4 (sl j) (sl i) (sl k) =
        (incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k)) * c4 (sl j) (sl i) (sl k) *
          (sample Y (thermal p lam))⁻¹ := by
      intro i j k; dsimp only [F]; rw [triple_weight]
      have hre : ∀ x : Fin D, (rankEquiv sl) ⟨sl x, ⟨x, rfl⟩⟩ = x := fun _ => rfl
      rw [hre j, hre i, hre k]; ring
    simp_rw [hpt, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  rw [← hfull_eq]
  unfold pinchLinearCentGamma
  rw [← Finset.sum_sub_distrib]
  have hp_nn : ∀ u, 0 ≤ p_emp u := fun u => div_nonneg (Nat.cast_nonneg _) hDp.le
  have hdiff_pt : ∀ v u w,
      |(if u ≠ v ∧ w ≠ v ∧ u ≠ w then
          Joint.weightMean F v u w * ((D : ℝ) * (∑ T : RootedCactus 4,
            if DistinctCorners false false false false T then
              (cumulantProdFlatCent hl hJ₀ T (fun i : Fin 4 => ((![v, u, v, w] : Fin 4 → Fin J₀ × Fin J) i).1) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight p_emp ![v, u, v, w] B).prod).re
            else 0)) / (Joint.size (FibreOf sl v) + 1)
        else 0) -
        Joint.weightMean F v u w * (p_emp v * p_emp u * p_emp w) * c4 v u w| ≤
      B_F * M₄ *
        ((p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w +
         (if u = v then p_emp v * p_emp u * p_emp w else 0) +
         (if w = v then p_emp v * p_emp u * p_emp w else 0) +
         (if u = w then p_emp v * p_emp u * p_emp w else 0)) := by
    intro v u w
    have hcoeff_nn : 0 ≤ B_F * M₄ := mul_nonneg hBF_nn hM₄
    have hden_nn : 0 ≤ (p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w :=
      mul_nonneg (mul_nonneg (div_nonneg (hp_nn v) (Nat.cast_add_one_pos _).le) (hp_nn u)) (hp_nn w)
    have hpp_nn : 0 ≤ p_emp v * p_emp u * p_emp w := mul_nonneg (mul_nonneg (hp_nn v) (hp_nn u)) (hp_nn w)
    by_cases hd : u ≠ v ∧ w ≠ v ∧ u ≠ w
    · rw [if_pos hd, pinchLinearCent_inner_eq hl hJ₀ p_emp v u w]
      have hn1 : (Joint.size (FibreOf sl v) + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos _).ne'
      have halg : Joint.weightMean F v u w * ((D : ℝ) * (c4 v u w * (p_emp v * p_emp u * p_emp v * p_emp w))) /
            (Joint.size (FibreOf sl v) + 1) -
            Joint.weightMean F v u w * (p_emp v * p_emp u * p_emp w) * c4 v u w =
          -(Joint.weightMean F v u w * c4 v u w) *
            ((p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w) := by
        dsimp only [p_emp]; field_simp [hDp.ne', hn1]; ring
      rw [halg, abs_mul, abs_neg, abs_mul, abs_of_nonneg hden_nn]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (hwm_bd v u w) (hc4_bd v u w) (abs_nonneg _) hBF_nn) hden_nn).trans ?_
      rw [if_neg hd.1, if_neg hd.2.1, if_neg hd.2.2, add_zero, add_zero, add_zero]
    · rw [if_neg hd, _root_.zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hpp_nn]
      have hor : u = v ∨ w = v ∨ u = w := by tauto
      have hite_ge : p_emp v * p_emp u * p_emp w ≤
          (p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w +
          (if u = v then p_emp v * p_emp u * p_emp w else 0) +
          (if w = v then p_emp v * p_emp u * p_emp w else 0) +
          (if u = w then p_emp v * p_emp u * p_emp w else 0) := by
        have i1 : 0 ≤ if u = v then p_emp v * p_emp u * p_emp w else 0 := by split_ifs <;> linarith
        have i2 : 0 ≤ if w = v then p_emp v * p_emp u * p_emp w else 0 := by split_ifs <;> linarith
        have i3 : 0 ≤ if u = w then p_emp v * p_emp u * p_emp w else 0 := by split_ifs <;> linarith
        rcases hor with rfl | rfl | rfl
        · rw [if_pos rfl] at i1 ⊢; linarith
        · rw [if_pos rfl] at i2 ⊢; linarith
        · rw [if_pos rfl] at i3 ⊢; linarith
      calc |Joint.weightMean F v u w| * (p_emp v * p_emp u * p_emp w) * |c4 v u w|
          = (|Joint.weightMean F v u w| * |c4 v u w|) * (p_emp v * p_emp u * p_emp w) := by ring
        _ ≤ (B_F * M₄) * (p_emp v * p_emp u * p_emp w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hwm_bd v u w) (hc4_bd v u w) (abs_nonneg _) hBF_nn) hpp_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left hite_ge hcoeff_nn
  have hsum1 : ∑ u : Fin J₀ × Fin J, p_emp u = 1 := empProb_sum_eq_one hD hJ₀ hJ perm
  have hsum2 : ∑ u : Fin J₀ × Fin J, (p_emp u) ^ 2 ≤ (J : ℝ)⁻¹ := empProb_sq_sum_le_inv_J hD hJ₀ hJ hJ₀D hJD perm
  have hsum_d : ∑ v : Fin J₀ × Fin J, p_emp v / (Joint.size (FibreOf sl v) + 1) ≤ ((J₀ : ℝ) * (J : ℝ)) / (D : ℝ) :=
    empProb_div_succ_sum_le hD hJ₀ hJ perm
  have hrhs_le : ∑ v, ∑ u, ∑ w,
      ((p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w +
       (if u = v then p_emp v * p_emp u * p_emp w else 0) +
       (if w = v then p_emp v * p_emp u * p_emp w else 0) +
       (if u = w then p_emp v * p_emp u * p_emp w else 0)) ≤
      ((J₀ : ℝ) * (J : ℝ)) / (D : ℝ) + 3 * (J : ℝ)⁻¹ := by
    simp_rw [Finset.sum_add_distrib]
    have s0 : ∑ v, ∑ u, ∑ w, (p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w =
        ∑ v, p_emp v / (Joint.size (FibreOf sl v) + 1) := by
      simp only [← Finset.mul_sum, hsum1, mul_one]
    have s1 : ∑ v, ∑ u, ∑ w, (if u = v then p_emp v * p_emp u * p_emp w else 0) =
        ∑ v, (p_emp v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum1, mul_one, sq]
    have s2 : ∑ v, ∑ u, ∑ w, (if w = v then p_emp v * p_emp u * p_emp w else 0) =
        ∑ v, (p_emp v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmid_unused : True := trivial
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ u, p_emp v * p_emp u * p_emp v
          = ∑ u, (p_emp v) ^ 2 * p_emp u := Finset.sum_congr rfl fun u _ => by ring
        _ = (p_emp v) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
    have s3 : ∑ v, ∑ u, ∑ w, (if u = w then p_emp v * p_emp u * p_emp w else 0) =
        ∑ u, (p_emp u) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← sq, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
    rw [s0, s1, s2, s3]; linarith only [hsum_d, hsum2]
  calc _ ≤ ∑ v, ∑ u, ∑ w, B_F * M₄ *
          ((p_emp v / (Joint.size (FibreOf sl v) + 1)) * p_emp u * p_emp w +
           (if u = v then p_emp v * p_emp u * p_emp w else 0) +
           (if w = v then p_emp v * p_emp u * p_emp w else 0) +
           (if u = w then p_emp v * p_emp u * p_emp w else 0)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun v _ => by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun u _ => by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun w _ => hdiff_pt v u w
    _ = B_F * M₄ * _ := by simp_rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrhs_le (mul_nonneg hBF_nn hM₄)

end CollisionAndDenominator

section NativeLimit

/-- Exact target native two-emission pinched coefficient `C_χ`. -/
def pinchNativeConst {lam : ℝ} (hl : 0 < lam) (p : Tags) : ℝ :=
  (∫ x, ∫ y, ∫ z,
    (incoming p lam y x * outgoing p lam y z) * nativeQCumulantDensity hl ![x, y, z, y]
    ∂prob hl ∂prob hl ∂prob hl) / cap hl (thermal p lam)

private theorem sum_coarseCellInd_eq_one_of_Ioc {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {x : ℝ} (hx : x ∈ Ioc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    ∑ α : Fin J₀, coarseCellInd hl hJ₀ α x = 1 := by
  have hlo0 : coarseEndpoint hl hJ₀ 0 (Nat.zero_le _) = -bohrRawRadius lam := by
    apply (cumulative_geometry hl).2.1.injOn (coarseEndpoint_mem hl hJ₀ 0 (Nat.zero_le _))
      ⟨le_rfl, by linarith [radius_pos hl]⟩
    rw [coarseEndpoint_cumulative, (cumulative_geometry hl).2.2.1]; simp
  have hhiJ : coarseEndpoint hl hJ₀ J₀ le_rfl = bohrRawRadius lam := by
    apply (cumulative_geometry hl).2.1.injOn (coarseEndpoint_mem hl hJ₀ J₀ le_rfl)
      ⟨by linarith [radius_pos hl], le_rfl⟩
    rw [coarseEndpoint_cumulative, (cumulative_geometry hl).2.2.2, div_self (Nat.cast_ne_zero.mpr hJ₀.ne')]
  have hex : ∃! α : Fin J₀, x ∈ coarseCellSet hl hJ₀ α := by
    have hmem : ∀ m : ℕ, (hm : m ≤ J₀) → x ≤ coarseEndpoint hl hJ₀ m hm →
        ∃ α : Fin J₀, x ∈ coarseCellSet hl hJ₀ α := by
      intro m
      induction m with
      | zero => intro _ hle; linarith [hx.1, hlo0]
      | succ m ih =>
        intro hm hle
        by_cases hprev : x ≤ coarseEndpoint hl hJ₀ m (Nat.le_of_succ_le hm)
        · exact ih (Nat.le_of_succ_le hm) hprev
        · exact ⟨⟨m, hm⟩, not_le.mp hprev, hle⟩
    obtain ⟨α, hα⟩ := hmem J₀ le_rfl (by linarith [hx.2, hhiJ])
    exact ⟨α, hα, fun β hβ => by
      by_contra hne; exact Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hne) hβ hα⟩
  obtain ⟨α₀, hα₀, huniq⟩ := hex
  rw [Finset.sum_eq_single α₀]
  · simp [coarseCellInd, hα₀]
  · intro β _ hne; have : x ∉ coarseCellSet hl hJ₀ β := fun h => hne (huniq β h); simp [coarseCellInd, this]
  · intro h; exact absurd (Finset.mem_univ α₀) h

private theorem coarse_quad_1d {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hmod : ∀ α : Fin J₀, ∀ x ∈ coarseCellSet hl hJ₀ α, |f x - f (coarseCentroid hl hJ₀ α)| ≤ ε) :
    |(J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, f (coarseCentroid hl hJ₀ α) - ∫ x, f x ∂prob hl| ≤ ε := by
  have hint_f : Integrable f (prob hl) := qLaw_integrable_of_continuousOn hl hf
  have hint_α : ∀ α : Fin J₀, Integrable (fun x => coarseCellInd hl hJ₀ α x * f x) (prob hl) := fun α =>
    hint_f.norm.mono' ((coarseCellInd_measurable hl hJ₀ α).mul hint_f.aestronglyMeasurable.measurable_mk).aestronglyMeasurable |> fun _ => by
      have hm_f : AEStronglyMeasurable f (prob hl) := hint_f.aestronglyMeasurable
      exact hint_f.norm.mono' ((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.mul hm_f)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (coarseCellInd_bounds hl hJ₀ α x).2)
  have hae_sum : ∀ᵐ x ∂prob hl, (∑ α : Fin J₀, coarseCellInd hl hJ₀ α x * f x) = f x := by
    have hne : ∀ᵐ x ∂prob hl, x ≠ -bohrRawRadius lam := by
      rw [ae_iff]; simpa [Set.setOf_eq_eq_singleton] using qLaw_singleton_zero hl (-bohrRawRadius lam)
    filter_upwards [qLaw_ae_mem_Icc hl, hne] with x hx hne
    rw [← Finset.sum_mul, sum_coarseCellInd_eq_one_of_Ioc hl hJ₀ ⟨lt_of_le_of_ne hx.1 hne.symm, hx.2⟩, one_mul]
  have hsplit : (∫ x, f x ∂prob hl) = ∑ α : Fin J₀, ∫ x, coarseCellInd hl hJ₀ α x * f x ∂prob hl := by
    rw [← integral_congr_ae hae_sum, integral_finset_sum _ (fun α _ => hint_α α)]
  have hq : (J₀ : ℝ)⁻¹ * ∑ α : Fin J₀, f (coarseCentroid hl hJ₀ α) =
      ∑ α : Fin J₀, ∫ x, coarseCellInd hl hJ₀ α x * f (coarseCentroid hl hJ₀ α) ∂prob hl := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_mul_const, integral_coarseCellInd hl hJ₀ α]
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  rw [hq, hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α : Fin J₀, |(∫ x, coarseCellInd hl hJ₀ α x * f (coarseCentroid hl hJ₀ α) ∂prob hl) -
          ∫ x, coarseCellInd hl hJ₀ α x * f x ∂prob hl|
      ≤ ∑ α : Fin J₀, (J₀ : ℝ)⁻¹ * ε := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hint_ind : Integrable (fun x => coarseCellInd hl hJ₀ α x) (prob hl) :=
          (integrable_const (1 : ℝ)).mono' (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1]
              exact (coarseCellInd_bounds hl hJ₀ α x).2)
        have hint_c : Integrable (fun x => coarseCellInd hl hJ₀ α x * f (coarseCentroid hl hJ₀ α)) (prob hl) :=
          hint_ind.mul_const _
        rw [← integral_sub hint_c (hint_α α), ← integral_coarseCellInd hl hJ₀ α, ← integral_mul_const]
        refine (abs_integral_le_integral_abs).trans (integral_mono (hint_c.sub (hint_α α)).abs
          (hint_ind.mul_const ε) fun x => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1, abs_sub_comm]
        by_cases hx : x ∈ coarseCellSet hl hJ₀ α
        · exact mul_le_mul_of_nonneg_left (hmod α x hx) (coarseCellInd_bounds hl hJ₀ α x).1
        · simp [coarseCellInd, hx]
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hJ₀p.ne', one_mul]

private theorem coarse_quad_3d {lam : ℝ} (hl : 0 < lam)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2)
      ((Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) ×ˢ
        Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {J₀ : ℕ} (hJ₀ : 0 < J₀) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmesh : coarseMeshDiam hl hJ₀ < δ)
    (huc_pt : ∀ {x y z x' y' z' : ℝ},
      x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      z ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      x' ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y' ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      z' ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      |x - x'| < δ → |y - y'| < δ → |z - z'| < δ → |F x y z - F x' y' z'| ≤ ε / 4) :
    |(J₀ : ℝ)⁻¹ * ∑ a : Fin J₀, (J₀ : ℝ)⁻¹ * ∑ b : Fin J₀, (J₀ : ℝ)⁻¹ * ∑ d : Fin J₀,
        F (coarseCentroid hl hJ₀ a) (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ d) -
      ∫ x, ∫ y, ∫ z, F x y z ∂prob hl ∂prob hl ∂prob hl| ≤ 3 * (ε / 4) := by
  let K0 := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hKc : IsCompact K0 := isCompact_Icc
  let c : Fin J₀ → ℝ := coarseCentroid hl hJ₀
  have hFz_c : ∀ x ∈ K0, ∀ y ∈ K0, ContinuousOn (fun z => F x y z) K0 := fun x hx y hy =>
    hF_c.comp (show Continuous (fun z : ℝ => ((x, y), z)) by fun_prop).continuousOn
      fun z hz => ⟨⟨hx, hy⟩, hz⟩
  let G (x y : ℝ) : ℝ := ∫ z, F x y z ∂prob hl
  have hG_c : ContinuousOn (fun r : ℝ × ℝ => G r.1 r.2) (K0 ×ˢ K0) := by
    refine continuousOn_iff_continuous_restrict.mpr (continuous_iff_continuousAt.mpr fun r₀ => ?_)
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨δ', hδ', huc'⟩ := Metric.uniformContinuousOn_iff.mp
      (((hKc.prod hKc).prod hKc).uniformContinuousOn_of_continuous hF_c) (η / 2) (half_pos hη)
    refine ⟨δ', hδ', fun r hr => ?_⟩
    rw [Real.dist_eq]
    dsimp only [Function.comp_apply, Set.restrict_apply, G]
    rw [← integral_sub (qLaw_integrable_of_continuousOn hl (hFz_c r.1.1 r.2.1 r.1.2 r.2.2))
      (qLaw_integrable_of_continuousOn hl (hFz_c r₀.1.1 r₀.2.1 r₀.1.2 r₀.2.2))]
    refine abs_integral_le_integral_abs.trans_lt ((integral_mono_ae
      ((qLaw_integrable_of_continuousOn hl (hFz_c r.1.1 r.2.1 r.1.2 r.2.2)).sub
        (qLaw_integrable_of_continuousOn hl (hFz_c r₀.1.1 r₀.2.1 r₀.1.2 r₀.2.2))).abs
      (integrable_const (η / 2)) ((qLaw_ae_mem_Icc hl).mono fun z hz => ?_)).trans_lt ?_)
    · dsimp only [Pi.sub_apply]
      exact (huc' ((r.1.1, r.1.2), z) ⟨r.2, hz⟩ ((r₀.1.1, r₀.1.2), z) ⟨r₀.2, hz⟩
        (by simpa [Subtype.dist_eq, Prod.dist_eq, hδ'] using hr)).le
    · rw [integral_const, probReal_univ, one_smul]; linarith only [hη]
  have hGx : ∀ t ∈ K0, ContinuousOn (fun y => G t y) K0 := fun t ht =>
    hG_c.comp (show Continuous (fun y : ℝ => (t, y)) by fun_prop).continuousOn fun y hy => ⟨ht, hy⟩
  have hH_c : ContinuousOn (fun x => ∫ y, G x y ∂prob hl) K0 := by
    refine continuousOn_iff_continuous_restrict.mpr (continuous_iff_continuousAt.mpr fun x₀ => ?_)
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨δ', hδ', huc'⟩ := Metric.uniformContinuousOn_iff.mp
      ((hKc.prod hKc).uniformContinuousOn_of_continuous hG_c) (η / 2) (half_pos hη)
    refine ⟨δ', hδ', fun x hx => ?_⟩
    rw [Real.dist_eq]
    dsimp only [Function.comp_apply, Set.restrict_apply]
    rw [← integral_sub
      (qLaw_integrable_of_continuousOn hl (hGx x.1 x.2))
      (qLaw_integrable_of_continuousOn hl (hGx x₀.1 x₀.2))]
    refine abs_integral_le_integral_abs.trans_lt ((integral_mono_ae
      ((qLaw_integrable_of_continuousOn hl (hGx x.1 x.2)).sub
        (qLaw_integrable_of_continuousOn hl (hGx x₀.1 x₀.2))).abs
      (integrable_const (η / 2)) ((qLaw_ae_mem_Icc hl).mono fun y hy => ?_)).trans_lt ?_)
    · dsimp only [Pi.sub_apply]
      exact (huc' (x.1, y) ⟨x.2, hy⟩ (x₀.1, y) ⟨x₀.2, hy⟩
        (by simpa [Prod.dist_eq, hδ'] using hx)).le
    · rw [integral_const, probReal_univ, one_smul]; linarith only [hη]
  have hstep1 : |(J₀ : ℝ)⁻¹ * ∑ a : Fin J₀, (∫ y, G (c a) y ∂prob hl) -
      ∫ x, ∫ y, G x y ∂prob hl ∂prob hl| ≤ ε / 4 := by
    refine coarse_quad_1d hl hJ₀ hH_c (by linarith only [hε]) fun a x hx => ?_
    have hxK := coarseCellSet_subset_Icc hl hJ₀ a hx
    have hcK := coarseCentroid_mem hl hJ₀ a
    have hdx : |x - c a| < δ := (abs_sub_coarseCentroid_le hl hJ₀ a hx).trans_lt hmesh
    rw [← integral_sub (qLaw_integrable_of_continuousOn hl (hGx x hxK))
      (qLaw_integrable_of_continuousOn hl (hGx (c a) hcK))]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      ((qLaw_integrable_of_continuousOn hl (hGx x hxK)).sub
        (qLaw_integrable_of_continuousOn hl (hGx (c a) hcK))).abs
      (integrable_const (ε / 4)) ((qLaw_ae_mem_Icc hl).mono fun y hy => ?_)).trans_eq (by simp [probReal_univ]))
    dsimp only [G, Pi.sub_apply]
    rw [← integral_sub (qLaw_integrable_of_continuousOn hl (hFz_c x hxK y hy))
      (qLaw_integrable_of_continuousOn hl (hFz_c (c a) hcK y hy))]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae
      ((qLaw_integrable_of_continuousOn hl (hFz_c x hxK y hy)).sub
        (qLaw_integrable_of_continuousOn hl (hFz_c (c a) hcK y hy))).abs
      (integrable_const (ε / 4)) ((qLaw_ae_mem_Icc hl).mono fun z hz =>
        huc_pt hxK hy hz hcK hy hz hdx (by simpa using hδ) (by simpa using hδ))).trans_eq (by simp [probReal_univ]))
  have hstep2 : ∀ a : Fin J₀, |(J₀ : ℝ)⁻¹ * ∑ b : Fin J₀, G (c a) (c b) -
      ∫ y, G (c a) y ∂prob hl| ≤ ε / 4 := by
    intro a
    have haK := coarseCentroid_mem hl hJ₀ a
    refine coarse_quad_1d hl hJ₀ (hGx (c a) haK) (by linarith only [hε]) fun b y hy => ?_
    have hyK := coarseCellSet_subset_Icc hl hJ₀ b hy
    have hbK := coarseCentroid_mem hl hJ₀ b
    have hdy : |y - c b| < δ := (abs_sub_coarseCentroid_le hl hJ₀ b hy).trans_lt hmesh
    dsimp only [G, Pi.sub_apply]
    rw [← integral_sub (qLaw_integrable_of_continuousOn hl (hFz_c (c a) haK y hyK))
      (qLaw_integrable_of_continuousOn hl (hFz_c (c a) haK (c b) hbK))]
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae
      ((qLaw_integrable_of_continuousOn hl (hFz_c (c a) haK y hyK)).sub
        (qLaw_integrable_of_continuousOn hl (hFz_c (c a) haK (c b) hbK))).abs
      (integrable_const (ε / 4)) ((qLaw_ae_mem_Icc hl).mono fun z hz =>
        huc_pt haK hyK hz haK hbK hz (by simpa using hδ) hdy (by simpa using hδ))).trans_eq (by simp [probReal_univ]))
  have hstep3 : ∀ a b : Fin J₀, |(J₀ : ℝ)⁻¹ * ∑ d : Fin J₀, F (c a) (c b) (c d) -
      G (c a) (c b)| ≤ ε / 4 := fun a b =>
    coarse_quad_1d hl hJ₀ (hFz_c (c a) (coarseCentroid_mem hl hJ₀ a) (c b) (coarseCentroid_mem hl hJ₀ b))
      (by linarith only [hε]) fun d z hz =>
        huc_pt (coarseCentroid_mem hl hJ₀ a) (coarseCentroid_mem hl hJ₀ b)
          (coarseCellSet_subset_Icc hl hJ₀ d hz)
          (coarseCentroid_mem hl hJ₀ a) (coarseCentroid_mem hl hJ₀ b) (coarseCentroid_mem hl hJ₀ d)
          (by simpa using hδ) (by simpa using hδ) ((abs_sub_coarseCentroid_le hl hJ₀ d hz).trans_lt hmesh)
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have havg_bd : ∀ (f g : Fin J₀ → ℝ), (∀ x : Fin J₀, |f x - g x| ≤ ε / 4) →
      |(J₀ : ℝ)⁻¹ * ∑ x, f x - (J₀ : ℝ)⁻¹ * ∑ x, g x| ≤ ε / 4 := by
    intro f g hfg
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hJ₀p.le)]
    calc _ ≤ (J₀ : ℝ)⁻¹ * ∑ _x : Fin J₀, (ε / 4) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hfg x))
            (inv_nonneg.mpr hJ₀p.le)
      _ = ε / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hJ₀p.ne', one_mul]
  have ht3 : |(J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, (J₀ : ℝ)⁻¹ * ∑ d, F (c a) (c b) (c d) -
      (J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, G (c a) (c b)| ≤ ε / 4 :=
    havg_bd _ _ fun a => havg_bd _ _ fun b => hstep3 a b
  have ht2 : |(J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, G (c a) (c b) -
      (J₀ : ℝ)⁻¹ * ∑ a, ∫ y, G (c a) y ∂prob hl| ≤ ε / 4 :=
    havg_bd _ _ fun a => hstep2 a
  linarith only [abs_sub_le
    ((J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, (J₀ : ℝ)⁻¹ * ∑ d, F (c a) (c b) (c d))
    ((J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, G (c a) (c b))
    (∫ x, ∫ y, G x y ∂prob hl ∂prob hl),
    abs_sub_le
    ((J₀ : ℝ)⁻¹ * ∑ a, (J₀ : ℝ)⁻¹ * ∑ b, G (c a) (c b))
    ((J₀ : ℝ)⁻¹ * ∑ a, ∫ y, G (c a) y ∂prob hl)
    (∫ x, ∫ y, G x y ∂prob hl ∂prob hl), ht3, ht2, hstep1]

/-- Deterministic quadrature convergence `pinchQuadNum / pinchQuadDen → pinchNativeConst hl p`
as `J₀ i → ∞`, valid for all smooth tag pairs `p` without any support restriction. -/
theorem pinchQuadRatio_tendsto_nativeConst {lam : ℝ} (hl : 0 < lam)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    {J₀ : ℕ → ℕ} (hJ₀_pos : ∀ i, 0 < J₀ i) (hJ₀_top : Tendsto J₀ atTop atTop) :
    Tendsto (fun i => pinchQuadNum hl (hJ₀_pos i) p / pinchQuadDen hl (hJ₀_pos i) p)
      atTop (𝓝 (pinchNativeConst hl p)) := by
  obtain ⟨A, L, m, M_th, hA, hL, hm, hMth, hth, hw, huc⟩ := physical_weights_uc_on_chamber hl p hΦ hΩ h₁ h₂
  let K0 := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hKc : IsCompact K0 := isCompact_Icc
  have hraw_ch : bohrRawRadius lam ≤ chamber lam := (band_inside hl).le.trans (chamber_large hl).le
  have hK0_ch : ∀ x ∈ K0, |x| ≤ chamber lam := fun x hx => (abs_le.mpr hx).trans hraw_ch
  have hmesh_zero : Tendsto (fun i => coarseMeshDiam hl (hJ₀_pos i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => coarseMeshDiam_nonneg hl (hJ₀_pos i))
      (fun i => coarseMeshDiam_le hl (hJ₀_pos i))
      (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp hJ₀_top)).const_mul (quantileWidthConst hl))
  have hden_lim : Tendsto (fun i => pinchQuadDen hl (hJ₀_pos i) p) atTop (𝓝 (cap hl (thermal p lam))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, huc_th, _⟩ := huc (ε / 2) (half_pos hε)
    rw [← Filter.eventually_atTop]
    filter_upwards [hmesh_zero.eventually (gt_mem_nhds hδ)] with i hi
    rw [Real.dist_eq]
    have hle := coarse_quad_1d hl (hJ₀_pos i) (thermal_reg p lam).continuous.continuousOn
      (half_pos hε).le fun α x hx =>
        huc_th x _ (hK0_ch x (coarseCellSet_subset_Icc hl (hJ₀_pos i) α hx))
          (hK0_ch _ (coarseCentroid_mem hl (hJ₀_pos i) α))
          ((abs_sub_coarseCentroid_le hl (hJ₀_pos i) α hx).trans_lt hi)
    exact hle.trans_lt (half_lt_self hε)
  have hden_pos : 0 < cap hl (thermal p lam) := by
    refine lt_of_lt_of_le hm ?_
    have hae : ∀ᵐ x ∂prob hl, m ≤ thermal p lam x :=
      (qLaw_ae_mem_Icc hl).mono fun x hx => (hth x (hK0_ch x hx)).1
    have := integral_mono_ae (integrable_const m)
      (qLaw_integrable_of_continuousOn hl (thermal_reg p lam).continuous.continuousOn) hae
    simpa [cap, integral_const, probReal_univ] using this
  let F (x y z : ℝ) : ℝ :=
    (incoming p lam y x * outgoing p lam y z) * nativeQCumulantDensity hl ![x, y, z, y]
  have hF_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2) ((K0 ×ˢ K0) ×ˢ K0) := by
    let gExt (q : (ℝ × ℝ) × ℝ) : ℝ :=
      (thermal p lam q.1.1 * extendedTag p lam p.χ₁ q.1.1 q.1.2 * rise q.1.1 q.1.2) *
        (extendedTag p lam p.χ₂ q.1.2 q.2 * rise q.1.2 q.2)
    have hg_c : Continuous gExt := by
      have hc1 := (extended_smooth hl p hΩ h₁).continuous
      have hc2 := (extended_smooth hl p hΩ h₂).continuous
      have hth_c := (thermal_reg p lam).continuous
      have hrise : Continuous (fun r : ℝ × ℝ => rise r.1 r.2) := by unfold rise; fun_prop
      exact (((hth_c.comp (continuous_fst.comp continuous_fst)).mul (hc1.comp continuous_fst)).mul
        (hrise.comp continuous_fst)).mul
        ((hc2.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
          (hrise.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have hc4_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => nativeQCumulantDensity hl ![q.1.1, q.1.2, q.2, q.1.2])
        ((K0 ×ˢ K0) ×ˢ K0) := by
      have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ => (![q.1.1, q.1.2, q.2, q.1.2] : Fin 4 → ℝ)) :=
        continuous_pi fun r => by
          fin_cases r
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd
          · exact continuous_snd.comp continuous_fst
      exact (nativeQCumulantDensity_continuousOn hl 4).comp hmap.continuousOn fun q hq r _ => by
        fin_cases r <;> first | exact hq.1.1 | exact hq.1.2 | exact hq.2
    refine (hg_c.continuousOn.mul hc4_c).congr fun q hq => ?_
    have hxw := (hK0_ch q.1.1 hq.1.1).trans (chamber_fits lam)
    have hyw := (hK0_ch q.1.2 hq.1.2).trans (chamber_fits lam)
    have hzw := (hK0_ch q.2 hq.2).trans (chamber_fits lam)
    dsimp only [F, gExt, incoming, outgoing, Pi.mul_apply]
    rw [mul_assoc (thermal p lam q.1.1) (extendedTag p lam p.χ₁ q.1.1 q.1.2),
      tag_matches hl p hΦ hΩ hxw hyw, tag_matches hl p hΦ hΩ hyw hzw]
  have hnum_lim : Tendsto (fun i => pinchQuadNum hl (hJ₀_pos i) p) atTop
      (𝓝 (∫ x, ∫ y, ∫ z, F x y z ∂prob hl ∂prob hl ∂prob hl)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_F, hMF⟩ := ((hKc.prod hKc).prod hKc).exists_bound_of_continuousOn hF_c
    have hMF_nn : 0 ≤ M_F := (norm_nonneg _).trans (hMF ((0, 0), 0)
      ⟨⟨⟨by linarith [radius_pos hl], (radius_pos hl).le⟩, ⟨by linarith [radius_pos hl], (radius_pos hl).le⟩⟩,
       ⟨by linarith [radius_pos hl], (radius_pos hl).le⟩⟩)
    obtain ⟨δ, hδ, hucF⟩ := Metric.uniformContinuousOn_iff.mp
      (((hKc.prod hKc).prod hKc).uniformContinuousOn_of_continuous hF_c) (ε / 4) (by linarith only [hε])
    have huc_pt : ∀ {x y z x' y' z' : ℝ},
        x ∈ K0 → y ∈ K0 → z ∈ K0 → x' ∈ K0 → y' ∈ K0 → z' ∈ K0 →
        |x - x'| < δ → |y - y'| < δ → |z - z'| < δ → |F x y z - F x' y' z'| ≤ ε / 4 := by
      intro x y z x' y' z' hx hy hz hx' hy' hz' dx dy dz
      exact (hucF ((x, y), z) ⟨⟨hx, hy⟩, hz⟩ ((x', y'), z') ⟨⟨hx', hy'⟩, hz'⟩
        (by simp [Prod.dist_eq, Real.dist_eq, dx, dy, dz])).le
    rw [← Filter.eventually_atTop]
    filter_upwards [hmesh_zero.eventually (gt_mem_nhds hδ)] with i hi
    rw [Real.dist_eq]
    have hq_rew : pinchQuadNum hl (hJ₀_pos i) p =
        (J₀ i : ℝ)⁻¹ * ∑ a, (J₀ i : ℝ)⁻¹ * ∑ b, (J₀ i : ℝ)⁻¹ * ∑ d,
          F (coarseCentroid hl (hJ₀_pos i) a) (coarseCentroid hl (hJ₀_pos i) b) (coarseCentroid hl (hJ₀_pos i) d) := by
      unfold pinchQuadNum; simp only [← Finset.mul_sum]; dsimp only [F]; ring
    rw [hq_rew]
    exact (coarse_quad_3d hl F hF_c (hJ₀_pos i) hε hδ hi huc_pt).trans_lt (by linarith only [hε])
  exact hnum_lim.div hden_lim hden_pos.ne'

end NativeLimit

end SixBirdsBH.Replica.Gravitational.WallChart
