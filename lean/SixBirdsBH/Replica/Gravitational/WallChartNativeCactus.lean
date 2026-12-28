import SixBirdsBH.Replica.Gravitational.WallChartNativeBridge

/-!
# M4B.3 Native Cactus Bridge & Q6 Transfer #1

Establishes:
1. **Section 1 — Open-`A`-Leg Factorization (`FpfInvolution` form):**
   For any `wsL, wsM, wsR : List (ℕ ⊕ Unit)` and any predicate `P` on the external `B`-involution,
   isolating `B`-chords inside `wsM` factors cleanly into
   `∑ m ≤ mixedLen wsM, openLegWeight q wsM m * fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR) P`,
   and testing against `wsL = [Sum.inl m₀], wsR = []` proves
   `openLegWeight q wsM m = (qFact q m)⁻¹ * synchronizedTrace (nativeQ q) (qHermiteAlg q m * mixedAlg q wsM)`.
2. **Section 2 — Connected-`B` Component Partition & `RootedCactus` Decomposition:**
   Partitions all pairings of `abWord ns` by the connected component `V ⊆ Fin k` (`0 ∈ V`) of `0`
   in the `B`-chord crossing graph on `FpfInvolution k`, contracts every nonempty gap of `V` via
   Section 1, identifies the remaining connected outer block with `connectedBCoeff q` /
   `nativeBCumulantDensity`, and proves the exact `RootedCactus` expansion of `synchronizedTrace`,
   `Pinch.state (polyFieldWord ps)`, `nativeContinuousWordMean`, and `nativeCoarseMoment`.
3. **Section 3 — Q6 Transfer #1 (Individual `RootedCactus` `H^{-37}` Bounds & Edge Absorption):**
   Proves the 1D cell-covariance bound `|E_α(f g) - E_α(f) E_α(g)| ≤ Lip(f) Lip(g) d₀²`,
   individual `RootedCactus` weak `H^{-37}` bounds `≤ C_T d_{0,j}` (`k ≤ 12`) and repeated-middle
   connected-pinch bounds `≤ C_T J₀ d_{0,j}²`, and eventual schedule invariance via
   `BohrBeyPotential.bey_raw_edge_shape`.
-/

noncomputable section

open Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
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

set_option maxHeartbeats 800000

local instance {N : ℕ} : Fintype (FpfInvolution N) := by
  unfold FpfInvolution; infer_instance

private abbrev genB2C : SynchronizedAlgebra 2 := FreeAlgebra.ι ℝ (1 : Fin 2)

/-! ### Section 1: Open-`A`-leg factorization with arbitrary external `B`-predicate -/

section OpenLegFactorization

/-- Set of `B`-letter positions (`mixedColor ws x = 1`) in a mixed block word `ws`. -/
def bPosSet (ws : List (ℕ ⊕ Unit)) : Finset (Fin (mixedLen ws)) :=
  Finset.univ.filter fun x => mixedColor ws x = 1

/-- Number of `B`-letters (`Sum.inr ()`) in `ws`. -/
def bCount (ws : List (ℕ ⊕ Unit)) : ℕ := (bPosSet ws).card

/-- Order-preserving enumeration of the `B`-letter positions in `ws`. -/
def bPosEmb (ws : List (ℕ ⊕ Unit)) : Fin (bCount ws) ↪o Fin (mixedLen ws) :=
  (bPosSet ws).orderEmbOfFin rfl

theorem bPosEmb_color (ws : List (ℕ ⊕ Unit)) (i : Fin (bCount ws)) :
    mixedColor ws (bPosEmb ws i) = 1 :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (bPosSet ws) rfl i)).2

theorem mem_range_bPosEmb_iff (ws : List (ℕ ⊕ Unit)) (x : Fin (mixedLen ws)) :
    (∃ i : Fin (bCount ws), bPosEmb ws i = x) ↔ mixedColor ws x = 1 := by
  constructor
  · rintro ⟨i, rfl⟩; exact bPosEmb_color ws i
  · intro hx
    have hmem : x ∈ (bPosSet ws : Set (Fin (mixedLen ws))) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    rw [← Finset.range_orderEmbOfFin (bPosSet ws) rfl] at hmem
    exact Set.mem_range.mp hmem

/-- Position of `x` among `B`-letters of `ws`, given `mixedColor ws x = 1`. -/
def bPosIdx (ws : List (ℕ ⊕ Unit)) (x : Fin (mixedLen ws)) (hx : mixedColor ws x = 1) :
    Fin (bCount ws) :=
  ((mem_range_bPosEmb_iff ws x).mpr hx).choose

theorem bPosEmb_bPosIdx (ws : List (ℕ ⊕ Unit)) (x : Fin (mixedLen ws)) (hx : mixedColor ws x = 1) :
    bPosEmb ws (bPosIdx ws x hx) = x :=
  ((mem_range_bPosEmb_iff ws x).mpr hx).choose_spec

theorem bPosIdx_bPosEmb (ws : List (ℕ ⊕ Unit)) (i : Fin (bCount ws)) :
    bPosIdx ws (bPosEmb ws i) (bPosEmb_color ws i) = i :=
  (bPosEmb ws).injective (bPosEmb_bPosIdx ws _ _)

/-- Induced fixed-point-free involution on the `bCount ws` `B`-letters of `ws` from any
color-matching `f : FpfInvolution (mixedLen ws)`. -/
def bRestriction (ws : List (ℕ ⊕ Unit)) (f : FpfInvolution (mixedLen ws))
    (hf : fpfMatches (mixedColor ws) f) : FpfInvolution (bCount ws) :=
  ⟨fun i => bPosIdx ws (f.val (bPosEmb ws i)) ((hf (bPosEmb ws i)).trans (bPosEmb_color ws i)),
   ⟨fun i => by
      apply (bPosEmb ws).injective
      rw [bPosEmb_bPosIdx, bPosEmb_bPosIdx, f.property.1],
    fun i h => by
      have h1 := congrArg (bPosEmb ws) h
      rw [bPosEmb_bPosIdx] at h1
      exact f.property.2 (bPosEmb ws i) h1⟩⟩

theorem bPosEmb_bRestriction (ws : List (ℕ ⊕ Unit)) (f : FpfInvolution (mixedLen ws))
    (hf : fpfMatches (mixedColor ws) f) (i : Fin (bCount ws)) :
    bPosEmb ws ((bRestriction ws f hf).val i) = f.val (bPosEmb ws i) :=
  bPosEmb_bPosIdx ws (f.val (bPosEmb ws i)) ((hf (bPosEmb ws i)).trans (bPosEmb_color ws i))

/-- `bCount` is additive under list append (`bCount (ws₁ ++ ws₂) = bCount ws₁ + bCount ws₂`). -/
theorem bCount_append (ws₁ ws₂ : List (ℕ ⊕ Unit)) :
    bCount (ws₁ ++ ws₂) = bCount ws₁ + bCount ws₂ := by
  unfold bCount bPosSet
  let n₁ := mixedLen ws₁
  let n₂ := mixedLen ws₂
  have hlen : mixedLen (ws₁ ++ ws₂) = n₁ + n₂ := mixedLen_append ws₁ ws₂
  let S₁ : Finset (Fin (mixedLen (ws₁ ++ ws₂))) :=
    (Finset.univ.filter fun x : Fin (mixedLen (ws₁ ++ ws₂)) => mixedColor (ws₁ ++ ws₂) x = 1 ∧ x.val < n₁)
  let S₂ : Finset (Fin (mixedLen (ws₁ ++ ws₂))) :=
    (Finset.univ.filter fun x : Fin (mixedLen (ws₁ ++ ws₂)) => mixedColor (ws₁ ++ ws₂) x = 1 ∧ n₁ ≤ x.val)
  have hunion : (Finset.univ.filter fun x : Fin (mixedLen (ws₁ ++ ws₂)) => mixedColor (ws₁ ++ ws₂) x = 1) =
      S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; by_cases h : x.val < n₁
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, le_of_not_gt h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2.2
    have h2 := (Finset.mem_filter.mp hx2).2.2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2.2⟩ : Fin n₁))
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := (Finset.mem_filter.mp hx).2.1
        have h2 := (Finset.mem_filter.mp hx).2.2
        rwa [mixedColor_append_left ws₁ ws₂ x h2] at h1⟩)
      (fun x₁ _ x₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y hy => ⟨⟨y.val, lt_of_lt_of_eq (Nat.lt_add_right n₂ y.isLt) hlen.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [mixedColor_append_left ws₁ ws₂ _ y.isLt]
          exact (Finset.mem_filter.mp hy).2, y.isLt⟩, rfl⟩)
  · refine Finset.card_bij (fun x hx => (⟨x.val - n₁, by
        have hlt := lt_of_lt_of_eq x.isLt hlen
        have hge := (Finset.mem_filter.mp hx).2.2; omega⟩ : Fin n₂))
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := (Finset.mem_filter.mp hx).2.1
        have h2 := (Finset.mem_filter.mp hx).2.2
        rwa [mixedColor_append_right ws₁ ws₂ x h2] at h1⟩)
      (fun x₁ hx1 x₂ hx2 h => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hx1).2.2
        have h2 := (Finset.mem_filter.mp hx2).2.2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun y hy => ⟨⟨n₁ + y.val, lt_of_lt_of_eq (Nat.add_lt_add_left y.isLt n₁) hlen.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [mixedColor_append_right ws₁ ws₂ _ (Nat.le_add_right n₁ y.val)]
          have heq : (⟨(⟨n₁ + y.val, lt_of_lt_of_eq (Nat.add_lt_add_left y.isLt n₁) hlen.symm⟩ : Fin (mixedLen (ws₁ ++ ws₂))).val - mixedLen ws₁,
              by have hlt := lt_of_lt_of_eq (Nat.add_lt_add_left y.isLt n₁) hlen.symm; omega⟩ : Fin n₂) = y :=
            Fin.ext (by dsimp only [n₁]; omega)
          rw [heq]; exact (Finset.mem_filter.mp hy).2, Nat.le_add_right n₁ y.val⟩,
        Fin.ext (by dsimp only; omega)⟩)

theorem bCount_inl (m : ℕ) : bCount [Sum.inl m] = 0 := by
  unfold bCount bPosSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  have hx : x.val < m := by simpa [mixedLen] using x.isLt
  change ¬ ((if h : x.val < m then (0 : Fin 2) else _) = 1)
  rw [dif_pos hx]; decide

theorem bCount_cons_inl (m : ℕ) (ws : List (ℕ ⊕ Unit)) : bCount (Sum.inl m :: ws) = bCount ws := by
  have : Sum.inl m :: ws = [Sum.inl m] ++ ws := rfl
  rw [this, bCount_append, bCount_inl, zero_add]

theorem bCount_append_inl (wsL wsR : List (ℕ ⊕ Unit)) (m : ℕ) :
    bCount (wsL ++ Sum.inl m :: wsR) = bCount (wsL ++ wsR) := by
  rw [bCount_append, bCount_cons_inl, ← bCount_append]

/-- Predicate: `x` lies in the middle interval `[nL, nL + nM)`. -/
def isInMid (nL nM : ℕ) {N : ℕ} (x : Fin N) : Prop :=
  nL ≤ x.val ∧ x.val < nL + nM

instance (nL nM : ℕ) {N : ℕ} : DecidablePred (isInMid nL nM (N := N)) :=
  fun x => by unfold isInMid; infer_instance

/-- Predicate: no `B`-letter in the middle subword `wsM` pairs outside `wsM`. -/
def bIsolated (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR))) : Prop :=
  ∀ x : Fin (mixedLen (wsL ++ wsM ++ wsR)),
    isInMid (mixedLen wsL) (mixedLen wsM) x →
    mixedColor (wsL ++ wsM ++ wsR) x = 1 →
    isInMid (mixedLen wsL) (mixedLen wsM) (f.val x)

instance (wsL wsM wsR : List (ℕ ⊕ Unit)) : DecidablePred (bIsolated wsL wsM wsR) :=
  fun f => by unfold bIsolated; infer_instance

/-- Set of external `B`-positions (outside `[nL, nL + nM)`) in `wsL ++ wsM ++ wsR`. -/
def bExtPosSet (wsL wsM wsR : List (ℕ ⊕ Unit)) : Finset (Fin (mixedLen (wsL ++ wsM ++ wsR))) :=
  Finset.univ.filter fun x =>
    ¬ isInMid (mixedLen wsL) (mixedLen wsM) x ∧ mixedColor (wsL ++ wsM ++ wsR) x = 1

theorem card_bExtPosSet (wsL wsM wsR : List (ℕ ⊕ Unit)) :
    (bExtPosSet wsL wsM wsR).card = bCount (wsL ++ wsR) := by
  let nL := mixedLen wsL
  let nM := mixedLen wsM
  let nR := mixedLen wsR
  have hlenA : mixedLen (wsL ++ wsM ++ wsR) = nL + nM + nR := by
    simp only [mixedLen_append, nL, nM, nR]
  have hlenB : mixedLen (wsL ++ wsR) = nL + nR := mixedLen_append wsL wsR
  let emb : Fin (mixedLen (wsL ++ wsR)) → Fin (mixedLen (wsL ++ wsM ++ wsR)) := fun i =>
    if i.val < nL then ⟨i.val, lt_of_lt_of_eq (by have := lt_of_lt_of_eq i.isLt hlenB; omega) hlenA.symm⟩
    else ⟨i.val + nM, lt_of_lt_of_eq (by have := lt_of_lt_of_eq i.isLt hlenB; omega) hlenA.symm⟩
  have hemb_col : ∀ i, mixedColor (wsL ++ wsM ++ wsR) (emb i) = mixedColor (wsL ++ wsR) i := by
    intro i; dsimp only [emb]
    have hLM := mixedLen_append wsL wsM
    by_cases h1 : i.val < nL
    · rw [if_pos h1,
        mixedColor_append_left (wsL ++ wsM) wsR _ (by dsimp only; omega),
        mixedColor_append_left wsL wsM _ h1,
        mixedColor_append_left wsL wsR i h1]
    · rw [if_neg h1]
      have hge : nL ≤ i.val := le_of_not_gt h1
      rw [mixedColor_append_right (wsL ++ wsM) wsR _ (by dsimp only; omega),
        mixedColor_append_right wsL wsR i hge]
      congr 1; apply Fin.ext; dsimp only; omega
  unfold bExtPosSet bCount bPosSet
  symm
  refine Finset.card_bij (fun i _ => emb i)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hcol : mixedColor (wsL ++ wsR) i = 1 := (Finset.mem_filter.mp hi).2
      refine ⟨?_, by rw [hemb_col, hcol]⟩
      dsimp only [emb, isInMid]
      split_ifs with h1 <;> dsimp only <;> omega⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [emb] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega))
    (fun x hx => by
      have hnot := (Finset.mem_filter.mp hx).2.1
      have hcol := (Finset.mem_filter.mp hx).2.2
      dsimp only [isInMid] at hnot
      by_cases h1 : x.val < nL
      · refine ⟨⟨x.val, lt_of_lt_of_eq (by omega) hlenB.symm⟩, ?_, by
          apply Fin.ext; dsimp only [emb]; rw [if_pos h1]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hc := hemb_col ⟨x.val, lt_of_lt_of_eq (by omega) hlenB.symm⟩
        have he : emb ⟨x.val, lt_of_lt_of_eq (by omega) hlenB.symm⟩ = x := by
          apply Fin.ext; dsimp only [emb]; rw [if_pos h1]
        rw [he, hcol] at hc; exact hc.symm
      · have hge : nL + nM ≤ x.val := by omega
        have hxlt := lt_of_lt_of_eq x.isLt hlenA
        refine ⟨⟨x.val - nM, lt_of_lt_of_eq (by omega) hlenB.symm⟩, ?_, by
          apply Fin.ext; dsimp only [emb]; rw [if_neg (by omega)]; dsimp only; omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hc := hemb_col ⟨x.val - nM, lt_of_lt_of_eq (by omega) hlenB.symm⟩
        have he : emb ⟨x.val - nM, lt_of_lt_of_eq (by omega) hlenB.symm⟩ = x := by
          apply Fin.ext; dsimp only [emb]; rw [if_neg (by omega)]; dsimp only; omega
        rw [he, hcol] at hc; exact hc.symm)

/-- Order-preserving enumeration of the external `B`-positions of `wsL ++ wsM ++ wsR`. -/
def bExtPosEmb (wsL wsM wsR : List (ℕ ⊕ Unit)) :
    Fin (bCount (wsL ++ wsR)) ↪o Fin (mixedLen (wsL ++ wsM ++ wsR)) :=
  (bExtPosSet wsL wsM wsR).orderEmbOfFin (card_bExtPosSet wsL wsM wsR)

private theorem bRestrictionExt_exists (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)))
    (hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f)
    (hiso : bIsolated wsL wsM wsR f) (i : Fin (bCount (wsL ++ wsR))) :
    ∃ j : Fin (bCount (wsL ++ wsR)),
      bExtPosEmb wsL wsM wsR j = f.val (bExtPosEmb wsL wsM wsR i) := by
  have hclosed : ∀ x ∈ bExtPosSet wsL wsM wsR, f.val x ∈ bExtPosSet wsL wsM wsR := by
    intro x hx
    have h1 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmid => ?_, (hf x).trans h1.2⟩
    have := hiso (f.val x) hmid ((hf x).trans h1.2)
    rw [f.property.1] at this
    exact h1.1 this
  have hm : f.val (bExtPosEmb wsL wsM wsR i) ∈ (bExtPosSet wsL wsM wsR : Set _) :=
    Finset.mem_coe.mpr (hclosed _ (Finset.orderEmbOfFin_mem (bExtPosSet wsL wsM wsR) (card_bExtPosSet wsL wsM wsR) i))
  rw [← Finset.range_orderEmbOfFin (bExtPosSet wsL wsM wsR) (card_bExtPosSet wsL wsM wsR)] at hm
  exact Set.mem_range.mp hm

/-- Induced involution on the external `B`-letters of `wsL ++ wsM ++ wsR` from any matching,
`B`-isolated involution `f`. -/
def bRestrictionExt (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)))
    (hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f)
    (hiso : bIsolated wsL wsM wsR f) : FpfInvolution (bCount (wsL ++ wsR)) :=
  ⟨fun i => (bRestrictionExt_exists wsL wsM wsR f hf hiso i).choose,
   ⟨fun i => by
      apply (bExtPosEmb wsL wsM wsR).injective
      rw [(bRestrictionExt_exists wsL wsM wsR f hf hiso _).choose_spec,
        (bRestrictionExt_exists wsL wsM wsR f hf hiso i).choose_spec, f.property.1],
    fun i h => by
      have h1 := congrArg (bExtPosEmb wsL wsM wsR) h
      rw [(bRestrictionExt_exists wsL wsM wsR f hf hiso i).choose_spec] at h1
      exact f.property.2 _ h1⟩⟩

theorem bExtPosEmb_bRestrictionExt (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)))
    (hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f)
    (hiso : bIsolated wsL wsM wsR f) (i : Fin (bCount (wsL ++ wsR))) :
    bExtPosEmb wsL wsM wsR ((bRestrictionExt wsL wsM wsR f hf hiso).val i) =
      f.val (bExtPosEmb wsL wsM wsR i) :=
  (bRestrictionExt_exists wsL wsM wsR f hf hiso i).choose_spec

/-- Mixed block-Wick sum restricted to a predicate `P` on the `B`-involution `bRestriction ws f`. -/
def fpfMixedWickSumB (q : ℝ) (ws : List (ℕ ⊕ Unit))
    (P : FpfInvolution (bCount ws) → Prop) [DecidablePred P] : ℝ :=
  ∑ f : FpfInvolution (mixedLen ws),
    if hf : fpfMatches (mixedColor ws) f then
      if noIntraMixed ws f ∧ P (bRestriction ws f hf) then
        fpfCrossWeight (nativeQ q) (mixedColor ws) f
      else 0
    else 0

theorem fpfMixedWickSumB_true (q : ℝ) (ws : List (ℕ ⊕ Unit)) :
    fpfMixedWickSumB q ws (fun _ => True) = fpfMixedWickSum q ws := by
  unfold fpfMixedWickSumB fpfMixedWickSum
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : fpfMatches (mixedColor ws) f
  · by_cases hni : noIntraMixed ws f <;> simp [hf, hni]
  · simp [hf]

/-- `B`-isolated mixed Wick sum on `wsL ++ wsM ++ wsR` with predicate `P` on the external `B`-involution. -/
def fpfBIsolatedSum (q : ℝ) (wsL wsM wsR : List (ℕ ⊕ Unit))
    (P : FpfInvolution (bCount (wsL ++ wsR)) → Prop) [DecidablePred P] : ℝ :=
  ∑ f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)),
    if hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f then
      if hiso : bIsolated wsL wsM wsR f then
        if noIntraMixed (wsL ++ wsM ++ wsR) f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
          fpfCrossWeight (nativeQ q) (mixedColor (wsL ++ wsM ++ wsR)) f
        else 0
      else 0
    else 0

/-- Purely local open-`A`-leg weight `openLegWeight q wsM m` of the subword `wsM` with `m`
open `A`-legs exiting `wsM`. Depends ONLY on `(q, wsM, m)` — 100% independent of `wsL, wsR, P`. -/
def openLegWeight (q : ℝ) (wsM : List (ℕ ⊕ Unit)) (m : ℕ) : ℝ := by
  classical
  exact ∑ O ∈ (Finset.univ : Finset (Finset (Fin (mixedLen wsM)))).filter
      (fun O => O.card = m ∧ ∀ u ∈ O, mixedColor wsM u = 0),
    ∑ fInt : FpfInvolution Oᶜ.card,
      if fpfMatches (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt ∧
         (∀ i : Fin Oᶜ.card,
            mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl (fInt.val i)).val ≠
              mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl i).val) then
        fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt *
        ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
          if Oᶜ.orderEmbOfFin rfl i < u ∧ u < Oᶜ.orderEmbOfFin rfl (fInt.val i) then
            nativeQ q (mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) 0
          else 1
      else 0

/-- **Open-`A`-Leg Factorization Theorem:**
for EVERY `q : ℝ`, EVERY `wsL, wsM, wsR : List (ℕ ⊕ Unit)`, and EVERY predicate `P` on the
external `B`-involution `FpfInvolution (bCount (wsL ++ wsR))`,
```
fpfBIsolatedSum q wsL wsM wsR P =
  ∑ m ∈ Finset.range (mixedLen wsM + 1),
    openLegWeight q wsM m *
      fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR) (fun g => P (castFpf (bCount_append_inl wsL wsR m) g))
``` -/
theorem fpfBIsolatedSum_eq_sum_openLeg (q : ℝ) (wsL wsM wsR : List (ℕ ⊕ Unit))
    (P : FpfInvolution (bCount (wsL ++ wsR)) → Prop) [DecidablePred P] :
    fpfBIsolatedSum q wsL wsM wsR P =
      ∑ m ∈ Finset.range (mixedLen wsM + 1),
        openLegWeight q wsM m *
          fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR)
            (fun g => P (castFpf (bCount_append_inl wsL wsR m) g)) := by
  classical
  let wA := wsL ++ wsM ++ wsR
  let nL := mixedLen wsL
  let nM := mixedLen wsM
  let nR := mixedLen wsR
  have hLA : mixedLen wA = nL + nM + nR := by simp only [wA, mixedLen_append, nL, nM, nR]
  -- Helper: position in `wA` of middle index `u : Fin nM`
  let midPos (u : Fin nM) : Fin (mixedLen wA) :=
    ⟨nL + u.val, lt_of_lt_of_eq (by have := u.isLt; omega) hLA.symm⟩
  have hmid_in : ∀ u : Fin nM, isInMid nL nM (midPos u) := fun u =>
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt nL⟩
  have hmid_col : ∀ u : Fin nM, mixedColor wA (midPos u) = mixedColor wsM u := fun u => by
    have hLM := mixedLen_append wsL wsM
    change mixedColor (wsL ++ wsM ++ wsR) (midPos u) = mixedColor wsM u
    rw [mixedColor_append_left (wsL ++ wsM) wsR _ (by dsimp only [midPos]; have := u.isLt; omega)]
    rw [mixedColor_append_right wsL wsM _ (Nat.le_add_right _ _)]
    congr 1; apply Fin.ext; dsimp only [midPos]; omega
  have hmid_slot : ∀ u : Fin nM, mixedSlotOf wA (midPos u).val = wsL.length + mixedSlotOf wsM u.val := fun u => by
    change mixedSlotOf (wsL ++ wsM ++ wsR) (nL + u.val) = _
    rw [mixedSlotOf_append_left (wsL ++ wsM) wsR (by rw [mixedLen_append]; have := u.isLt; omega),
      mixedSlotOf_append_right wsL wsM]
  -- Open set `openSet f ⊆ Fin nM` of middle indices pairing outside `[nL, nL + nM)`
  let openSet (f : FpfInvolution (mixedLen wA)) : Finset (Fin nM) :=
    Finset.univ.filter fun u => ¬ isInMid nL nM (f.val (midPos u))
  -- Expand RHS over `(m, O)` into a sum over all valid `O : Finset (Fin nM)` with all color-0 elements
  let validO : Finset (Finset (Fin nM)) :=
    Finset.univ.filter fun O => ∀ u ∈ O, mixedColor wsM u = 0
  have hrhs_O : (∑ m ∈ Finset.range (nM + 1),
        openLegWeight q wsM m *
          fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR)
            (fun g => P (castFpf (bCount_append_inl wsL wsR m) g))) =
      ∑ O ∈ validO,
        (∑ fInt : FpfInvolution Oᶜ.card,
          if fpfMatches (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt ∧
             (∀ i : Fin Oᶜ.card,
                mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl (fInt.val i)).val ≠
                  mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl i).val) then
            fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt *
            ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
              if Oᶜ.orderEmbOfFin rfl i < u ∧ u < Oᶜ.orderEmbOfFin rfl (fInt.val i) then
                nativeQ q (mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) 0
              else 1
          else 0) *
        fpfMixedWickSumB q (wsL ++ Sum.inl O.card :: wsR)
          (fun g => P (castFpf (bCount_append_inl wsL wsR O.card) g)) := by
    trans ∑ m ∈ Finset.range (nM + 1), ∑ O ∈ validO.filter (fun O => O.card = m),
        (∑ fInt : FpfInvolution Oᶜ.card,
          if fpfMatches (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt ∧
             (∀ i : Fin Oᶜ.card,
                mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl (fInt.val i)).val ≠
                  mixedSlotOf wsM (Oᶜ.orderEmbOfFin rfl i).val) then
            fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) fInt *
            ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
              if Oᶜ.orderEmbOfFin rfl i < u ∧ u < Oᶜ.orderEmbOfFin rfl (fInt.val i) then
                nativeQ q (mixedColor wsM (Oᶜ.orderEmbOfFin rfl i)) 0
              else 1
          else 0) *
        fpfMixedWickSumB q (wsL ++ Sum.inl O.card :: wsR)
          (fun g => P (castFpf (bCount_append_inl wsL wsR O.card) g))
    · refine Finset.sum_congr rfl fun m _ => ?_
      unfold openLegWeight
      rw [Finset.sum_mul]
      have hfeq : (Finset.univ.filter fun O : Finset (Fin nM) => O.card = m ∧ ∀ u ∈ O, mixedColor wsM u = 0) =
          validO.filter (fun O => O.card = m) := by
        ext O; simp [validO, and_comm]
      rw [hfeq]
      refine Finset.sum_congr rfl fun O hO => ?_
      have hcard : O.card = m := (Finset.mem_filter.mp hO).2
      subst hcard; rfl
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun O : Finset (Fin nM) => O.card)
        (fun O _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ O)))]
  -- Partition LHS by `openSet f ∈ validO`!
  have hlhs_O : fpfBIsolatedSum q wsL wsM wsR P =
      ∑ O ∈ validO,
        ∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O),
          if hf : fpfMatches (mixedColor wA) f then
            if hiso : bIsolated wsL wsM wsR f then
              if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
                fpfCrossWeight (nativeQ q) (mixedColor wA) f
              else 0
            else 0
          else 0 := by
    let F : FpfInvolution (mixedLen wA) → ℝ := fun f =>
      if hf : fpfMatches (mixedColor wA) f then
        if hiso : bIsolated wsL wsM wsR f then
          if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
            fpfCrossWeight (nativeQ q) (mixedColor wA) f
          else 0
        else 0
      else 0
    change (∑ f : FpfInvolution (mixedLen wA), F f) =
      ∑ O ∈ validO, ∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O), F f
    have hfib : (∑ O ∈ validO, ∑ f ∈ (Finset.univ.filter fun f : FpfInvolution (mixedLen wA) => openSet f ∈ validO).filter
        (fun f => openSet f = O), F f) =
        ∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f ∈ validO), F f :=
      Finset.sum_fiberwise_of_maps_to (fun f hf => (Finset.mem_filter.mp hf).2) F
    have hfeq : ∀ O ∈ validO,
        (Finset.univ.filter fun f : FpfInvolution (mixedLen wA) => openSet f ∈ validO).filter (fun f => openSet f = O) =
        Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O) := fun O hO => by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hO, h⟩⟩
    have hsum_eq : (∑ O ∈ validO, ∑ f ∈ (Finset.univ.filter fun f : FpfInvolution (mixedLen wA) => openSet f ∈ validO).filter
        (fun f => openSet f = O), F f) =
        ∑ O ∈ validO, ∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O), F f :=
      Finset.sum_congr rfl fun O hO => by rw [hfeq O hO]
    rw [← hsum_eq, hfib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf_not => ?_
    dsimp only [F]
    by_cases hfm : fpfMatches (mixedColor wA) f
    · by_cases hiso : bIsolated wsL wsM wsR f
      · exfalso; apply hf_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩⟩
        have hnot := (Finset.mem_filter.mp hu).2
        have hne : mixedColor wsM u ≠ 1 := fun h1 =>
          hnot (hiso (midPos u) (hmid_in u) ((hmid_col u).trans h1))
        have hlt := (mixedColor wsM u).isLt
        exact Fin.ext (by omega)
      · simp [hfm, hiso]
    · simp [hfm]
  rw [hlhs_O, hrhs_O]
  refine Finset.sum_congr rfl fun O hO => ?_
  have hO_col : ∀ u ∈ O, mixedColor wsM u = 0 := (Finset.mem_filter.mp hO).2
  -- Fix `O ∈ validO`: construct the exact bijection `(fInt, fExt) ↦ f`!
  let m := O.card
  let wE := wsL ++ Sum.inl m :: wsR
  have hLE : mixedLen wE = nL + m + nR := by simp only [wE, mixedLen_append, mixedLen, nL, nR]; omega
  let embO : Fin m ↪o Fin nM := O.orderEmbOfFin rfl
  let embI : Fin Oᶜ.card ↪o Fin nM := Oᶜ.orderEmbOfFin rfl
  -- Strictly monotone embedding `embExt : Fin (mixedLen wE) ↪o Fin (mixedLen wA)`
  let embExtFun (k : Fin (mixedLen wE)) : Fin (mixedLen wA) :=
    if h1 : k.val < nL then
      ⟨k.val, lt_of_lt_of_eq (by have := lt_of_lt_of_eq k.isLt hLE; omega) hLA.symm⟩
    else if h2 : k.val < nL + m then
      midPos (embO ⟨k.val - nL, by omega⟩)
    else
      ⟨nL + nM + (k.val - (nL + m)), lt_of_lt_of_eq (by have := lt_of_lt_of_eq k.isLt hLE; omega) hLA.symm⟩
  have hembExt_strict : StrictMono embExtFun := by
    intro a b hab
    change (embExtFun a).val < (embExtFun b).val
    have hab' : a.val < b.val := hab
    dsimp only [embExtFun]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
    · exact hab'
    · dsimp only [midPos]; omega
    · dsimp only; omega
    · omega
    · have hlt : (⟨a.val - nL, by omega⟩ : Fin m) < ⟨b.val - nL, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      have := embO.strictMono hlt
      dsimp only [midPos]; exact Nat.add_lt_add_left this nL
    · dsimp only [midPos]; have := (embO ⟨a.val - nL, by omega⟩).isLt; omega
    · omega
    · omega
    · dsimp only; omega
  let embExt : Fin (mixedLen wE) ↪o Fin (mixedLen wA) := OrderEmbedding.ofStrictMono embExtFun hembExt_strict
  let embInt : Fin Oᶜ.card ↪o Fin (mixedLen wA) :=
    OrderEmbedding.ofStrictMono (fun i => midPos (embI i)) (fun a b hab => by
      change nL + (embI a).val < nL + (embI b).val
      exact Nat.add_lt_add_left (embI.strictMono hab) nL)
  -- Disjointness & cover of `embExt` and `embInt`
  have hdisj_EI : ∀ (k : Fin (mixedLen wE)) (i : Fin Oᶜ.card), embExt k ≠ embInt i := by
    intro k i hEq
    have hv := congrArg Fin.val hEq
    change (embExtFun k).val = nL + (embI i).val at hv
    dsimp only [embExtFun] at hv
    split_ifs at hv with h1 h2
    · dsimp only at hv; omega
    · dsimp only [midPos] at hv
      have hu : embO ⟨k.val - nL, by omega⟩ = embI i := Fin.ext (by omega)
      have hm1 : embO ⟨k.val - nL, by omega⟩ ∈ O := Finset.orderEmbOfFin_mem O rfl _
      have hm2 : embI i ∈ Oᶜ := Finset.orderEmbOfFin_mem Oᶜ rfl _
      rw [hu] at hm1
      exact (Finset.mem_compl.mp hm2) hm1
    · dsimp only at hv; have := (embI i).isLt; omega
  have hmem_int_iff : ∀ x : Fin (mixedLen wA),
      (∃ i : Fin Oᶜ.card, embInt i = x) ↔
        ∃ (hx : isInMid nL nM x), (⟨x.val - nL, by have := hx.1; have := hx.2; omega⟩ : Fin nM) ∈ Oᶜ := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨hmid_in (embI i), ?_⟩
      convert Finset.orderEmbOfFin_mem Oᶜ rfl i using 1
      apply Fin.ext; change nL + (embI i).val - nL = (embI i).val; omega
    · rintro ⟨hx, hmem⟩
      let u : Fin nM := ⟨x.val - nL, by have := hx.1; have := hx.2; omega⟩
      have hmem' := Finset.mem_coe.mpr hmem
      rw [← Finset.range_orderEmbOfFin Oᶜ rfl] at hmem'
      obtain ⟨i, hi⟩ := Set.mem_range.mp hmem'
      refine ⟨i, Fin.ext ?_⟩
      change nL + (embI i).val = x.val
      have hv : (embI i).val = x.val - nL := congrArg Fin.val hi
      have := hx.1; omega
  have hmem_ext_iff : ∀ x : Fin (mixedLen wA),
      (∃ k : Fin (mixedLen wE), embExt k = x) ↔ ¬ (∃ i : Fin Oᶜ.card, embInt i = x) := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩ ⟨i, hi⟩; exact hdisj_EI k i hi.symm
    · intro hnot
      by_cases h1 : x.val < nL
      · refine ⟨⟨x.val, lt_of_lt_of_eq (by omega) hLE.symm⟩, Fin.ext ?_⟩
        change (embExtFun ⟨x.val, _⟩).val = x.val
        dsimp only [embExtFun]; rw [dif_pos h1]
      · by_cases h2 : x.val < nL + nM
        · have hxmid : isInMid nL nM x := ⟨le_of_not_gt h1, h2⟩
          let u : Fin nM := ⟨x.val - nL, by omega⟩
          have huO : u ∈ (O : Set (Fin nM)) := Finset.mem_coe.mpr (by
            by_contra huN
            exact hnot ((hmem_int_iff x).mpr ⟨hxmid, Finset.mem_compl.mpr huN⟩))
          rw [← Finset.range_orderEmbOfFin O rfl] at huO
          obtain ⟨j, hj⟩ := Set.mem_range.mp huO
          refine ⟨⟨nL + j.val, lt_of_lt_of_eq (by have := j.isLt; omega) hLE.symm⟩, Fin.ext ?_⟩
          change (embExtFun ⟨nL + j.val, _⟩).val = x.val
          dsimp only [embExtFun]
          rw [dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
          have hj' : (⟨nL + j.val - nL, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; dsimp only [midPos]
          have hv : (embO j).val = x.val - nL := congrArg Fin.val hj
          have := hxmid.1; omega
        · have hxlt := lt_of_lt_of_eq x.isLt hLA
          refine ⟨⟨nL + m + (x.val - (nL + nM)), lt_of_lt_of_eq (by omega) hLE.symm⟩, Fin.ext ?_⟩
          change (embExtFun ⟨nL + m + (x.val - (nL + nM)), _⟩).val = x.val
          dsimp only [embExtFun]
          rw [dif_neg (by omega), dif_neg (by omega)]; dsimp only; omega
  -- Color preservation for `embExt` and `embInt`
  have hembExt_col : ∀ k : Fin (mixedLen wE), mixedColor wA (embExt k) = mixedColor wE k := by
    intro k
    have hLM := mixedLen_append wsL wsM
    change mixedColor (wsL ++ wsM ++ wsR) (embExtFun k) = mixedColor (wsL ++ Sum.inl m :: wsR) k
    dsimp only [embExtFun]
    split_ifs with h1 h2
    · rw [mixedColor_append_left (wsL ++ wsM) wsR _ (by dsimp only; omega),
        mixedColor_append_left wsL wsM _ h1,
        mixedColor_append_left wsL _ k h1]
    · rw [hmid_col, hO_col _ (Finset.orderEmbOfFin_mem O rfl _)]
      rw [mixedColor_append_right wsL _ k (le_of_not_gt h1)]
      change 0 = if h : k.val - nL < m then (0 : Fin 2) else _
      rw [dif_pos (by omega)]
    · rw [mixedColor_append_right (wsL ++ wsM) wsR _ (by dsimp only; omega),
        mixedColor_append_right wsL _ k (by omega)]
      change mixedColor wsR ⟨_, _⟩ = if h : k.val - nL < m then (0 : Fin 2) else mixedColor wsR ⟨_, _⟩
      rw [dif_neg (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
  have hembInt_col : ∀ i : Fin Oᶜ.card, mixedColor wA (embInt i) = mixedColor wsM (embI i) :=
    fun i => hmid_col (embI i)
  -- `embExt` maps `isInMid nL nM` iff `k` lies in the `Sum.inl m` slot `[nL, nL + m)`!
  have hembExt_mid_iff : ∀ k : Fin (mixedLen wE),
      isInMid nL nM (embExt k) ↔ (nL ≤ k.val ∧ k.val < nL + m) := by
    intro k
    change isInMid nL nM (embExtFun k) ↔ _
    dsimp only [embExtFun, isInMid]
    split_ifs with h1 h2
    · dsimp only; constructor <;> intro h <;> omega
    · dsimp only [midPos]; have := (embO ⟨k.val - nL, by omega⟩).isLt
      constructor <;> intro h <;> omega
    · dsimp only; constructor <;> intro h <;> omega
  -- Slot relationship for `embExt`: two indices in `wE` share a slot iff either both are in `wsL`
  -- with same `wsL`-slot, both in `wsR` with same `wsR`-slot, or both in `Sum.inl m`!
  have hembExt_slot_L : ∀ k : Fin (mixedLen wE), k.val < nL →
      mixedSlotOf wA (embExt k).val = mixedSlotOf wE k.val := fun k hk => by
    have hev : (embExt k).val = k.val := by change (embExtFun k).val = k.val; simp [embExtFun, hk]
    rw [hev]
    change mixedSlotOf (wsL ++ wsM ++ wsR) k.val = mixedSlotOf (wsL ++ Sum.inl m :: wsR) k.val
    rw [List.append_assoc, mixedSlotOf_append_left wsL _ hk, mixedSlotOf_append_left wsL _ hk]
  have hembExt_slot_R : ∀ k : Fin (mixedLen wE), nL + m ≤ k.val →
      mixedSlotOf wA (embExt k).val = wsL.length + wsM.length + mixedSlotOf wsR (k.val - (nL + m)) ∧
      mixedSlotOf wE k.val = wsL.length + 1 + mixedSlotOf wsR (k.val - (nL + m)) := fun k hk => by
    have hev : (embExt k).val = nL + nM + (k.val - (nL + m)) := by
      change (embExtFun k).val = _; dsimp only [embExtFun]
      rw [dif_neg (by omega), dif_neg (by omega)]
    constructor
    · rw [hev]
      change mixedSlotOf (wsL ++ wsM ++ wsR) (mixedLen wsL + mixedLen wsM + _) = _
      rw [← mixedLen_append wsL wsM, mixedSlotOf_append_right (wsL ++ wsM) wsR, List.length_append]
    · have hk2 : k.val = nL + (m + (k.val - (nL + m))) := by omega
      change mixedSlotOf (wsL ++ Sum.inl m :: wsR) k.val = _
      conv_lhs => rw [hk2]
      rw [mixedSlotOf_append_right wsL]
      simp only [mixedSlotOf, show ¬ (m + (k.val - (nL + m)) < m) by omega, ↓reduceIte,
        show m + (k.val - (nL + m)) - m = k.val - (nL + m) by omega]; omega
  have hembExt_slot_M : ∀ k : Fin (mixedLen wE), nL ≤ k.val → k.val < nL + m →
      mixedSlotOf wE k.val = wsL.length := fun k h1 h2 => by
    have hk2 : k.val = nL + (k.val - nL) := by omega
    change mixedSlotOf (wsL ++ Sum.inl m :: wsR) k.val = _
    rw [hk2, mixedSlotOf_append_right wsL]
    simp [mixedSlotOf, show k.val - nL < m by omega]
  -- Define `liftPair : FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE) → FpfInvolution (mixedLen wA)`!
  let liftPair (p : FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE)) : FpfInvolution (mixedLen wA) :=
    ⟨fun x =>
      if hI : ∃ i : Fin Oᶜ.card, embInt i = x then embInt (p.1.val hI.choose)
      else embExt (p.2.val ((hmem_ext_iff x).mpr hI).choose),
     ⟨fun x => by
        by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
        · simp only [hI, ↓reduceDIte]
          have hI2 : ∃ i : Fin Oᶜ.card, embInt i = embInt (p.1.val hI.choose) := ⟨p.1.val hI.choose, rfl⟩
          rw [dif_pos hI2, embInt.injective hI2.choose_spec, p.1.property.1, hI.choose_spec]
        · simp only [hI, ↓reduceDIte]
          have hE := (hmem_ext_iff x).mpr hI
          have hI2 : ¬ (∃ i : Fin Oᶜ.card, embInt i = embExt (p.2.val hE.choose)) :=
            fun ⟨i, hi⟩ => hdisj_EI _ i hi.symm
          rw [dif_neg hI2, embExt.injective ((hmem_ext_iff _).mpr hI2).choose_spec, p.2.property.1, hE.choose_spec],
      fun x => by
        by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
        · simp only [hI, ↓reduceDIte]
          intro hEq
          have h1 := hEq.trans hI.choose_spec.symm
          exact p.1.property.2 _ (embInt.injective h1)
        · simp only [hI, ↓reduceDIte]
          intro hEq
          have hE := (hmem_ext_iff x).mpr hI
          have h1 := hEq.trans hE.choose_spec.symm
          exact p.2.property.2 _ (embExt.injective h1)⟩⟩
  have hlift_int : ∀ p i, (liftPair p).val (embInt i) = embInt (p.1.val i) := fun p i => by
    dsimp only [liftPair]
    have hI : ∃ j : Fin Oᶜ.card, embInt j = embInt i := ⟨i, rfl⟩
    rw [dif_pos hI, embInt.injective hI.choose_spec]
  have hlift_ext : ∀ p k, (liftPair p).val (embExt k) = embExt (p.2.val k) := fun p k => by
    dsimp only [liftPair]
    have hI : ¬ (∃ i : Fin Oᶜ.card, embInt i = embExt k) := fun ⟨i, hi⟩ => hdisj_EI k i hi.symm
    rw [dif_neg hI, embExt.injective ((hmem_ext_iff _).mpr hI).choose_spec]
  have hlift_inj : Function.Injective liftPair := by
    intro p₁ p₂ hEq
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun k => ?_))
    · have h := congrFun (congrArg Subtype.val hEq) (embInt i)
      rw [hlift_int, hlift_int] at h; exact embInt.injective h
    · have h := congrFun (congrArg Subtype.val hEq) (embExt k)
      rw [hlift_ext, hlift_ext] at h; exact embExt.injective h
  -- Rewrite RHS product of sums as a single sum over `p : FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE)`!
  unfold fpfMixedWickSumB
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  change _ = ∑ p : FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE),
      (if fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
          (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) then
        fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
        ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
          if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1
      else 0) *
      (if hf : fpfMatches (mixedColor wE) p.2 then
        if noIntraMixed wE p.2 ∧ P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
          fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
        else 0
      else 0)
  -- Compare with LHS sum over `f ∈ filter (openSet f = O)` via `liftPair`!
  -- First filter the product set to pairs where `p.2` satisfies `noIntraMixed wE p.2` (so `openSet (liftPair p) = O`)!
  let rhsGood : Finset (FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE)) :=
    Finset.univ.filter fun p => noIntraMixed wE p.2
  have hrhs_filt : (∑ p : FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE),
        (if fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
            (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) then
          fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1
        else 0) *
        (if hf : fpfMatches (mixedColor wE) p.2 then
          if noIntraMixed wE p.2 ∧ P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
            fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
          else 0
        else 0)) =
      ∑ p ∈ rhsGood,
        (if fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
            (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) then
          fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1
        else 0) *
        (if hf : fpfMatches (mixedColor wE) p.2 then
          if noIntraMixed wE p.2 ∧ P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
            fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
          else 0
        else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    have hnot : ¬ noIntraMixed wE p.2 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases hf : fpfMatches (mixedColor wE) p.2 <;> simp [hf, hnot]
  rw [hrhs_filt]
  -- Similarly filter LHS to `noIntraMixed wA f ∧ bIsolated wsL wsM wsR f`
  let lhsGood : Finset (FpfInvolution (mixedLen wA)) :=
    Finset.univ.filter fun f => openSet f = O ∧ noIntraMixed wA f ∧ bIsolated wsL wsM wsR f
  have hlhs_filt : (∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O),
        if hf : fpfMatches (mixedColor wA) f then
          if hiso : bIsolated wsL wsM wsR f then
            if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f
            else 0
          else 0
        else 0) =
      ∑ f ∈ lhsGood,
        if hf : fpfMatches (mixedColor wA) f then
          if hiso : bIsolated wsL wsM wsR f then
            if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f
            else 0
          else 0
        else 0 := by
    symm
    refine Finset.sum_subset (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩)
      fun f hf hf_not => ?_
    have ho : openSet f = O := (Finset.mem_filter.mp hf).2
    by_cases hfm : fpfMatches (mixedColor wA) f
    · by_cases hiso : bIsolated wsL wsM wsR f
      · have hnot : ¬ noIntraMixed wA f := fun hni => hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hni, hiso⟩)
        simp [hfm, hiso, hnot]
      · simp [hfm, hiso]
    · simp [hfm]
  rw [hlhs_filt]
  -- Also narrow `rhsGood` to pairs with `fpfMatches` on both and `noIntra` on `p.1`!
  -- Actually `liftPair` ALREADY maps `p ∈ rhsGood` into `openSet (liftPair p) = O`, so let's map `p ∈ rhsGood`
  -- to `f ∈ filter (openSet f = O)` (not `lhsGood`!) — even simpler, zero extra condition checks in `hi`!
  rw [← hlhs_filt]
  -- Wait: on `f ∈ filter (openSet f = O)`, `liftPair` is SURJECTIVE onto `f` with `openSet f = O`!
  -- Wait: if `openSet f = O`, then `f` preserves `embInt` and `embExt`, AND `f` sends every `u ∈ O` outside `[nL, nL + nM)`,
  -- which means `p.2` satisfies `noIntra` on `Sum.inl m`! Does `p.2` satisfy `noIntra` on `wsL` and `wsR`? Only if `noIntraMixed wA f`!
  -- So restrict BOTH sides to `noIntra` + `fpfMatches`!
  let lhsActive : Finset (FpfInvolution (mixedLen wA)) :=
    Finset.univ.filter fun f => openSet f = O ∧ fpfMatches (mixedColor wA) f ∧ bIsolated wsL wsM wsR f ∧ noIntraMixed wA f
  let rhsActive : Finset (FpfInvolution Oᶜ.card × FpfInvolution (mixedLen wE)) :=
    Finset.univ.filter fun p =>
      fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
      (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) ∧
      fpfMatches (mixedColor wE) p.2 ∧ noIntraMixed wE p.2
  have hlhs_act : (∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => openSet f = O),
        if hf : fpfMatches (mixedColor wA) f then
          if hiso : bIsolated wsL wsM wsR f then
            if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f
            else 0
          else 0
        else 0) =
      ∑ f ∈ lhsActive,
        if hf : fpfMatches (mixedColor wA) f then
          if hiso : bIsolated wsL wsM wsR f then
            if P (bRestrictionExt wsL wsM wsR f hf hiso) then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f
            else 0
          else 0
        else 0 := by
    trans ∑ f ∈ lhsActive,
        if hf : fpfMatches (mixedColor wA) f then
          if hiso : bIsolated wsL wsM wsR f then
            if noIntraMixed wA f ∧ P (bRestrictionExt wsL wsM wsR f hf hiso) then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f
            else 0
          else 0
        else 0
    · symm
      refine Finset.sum_subset (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩)
        fun f hf hf_not => ?_
      have ho := (Finset.mem_filter.mp hf).2
      by_cases hfm : fpfMatches (mixedColor wA) f
      · by_cases hiso : bIsolated wsL wsM wsR f
        · have hni : ¬ noIntraMixed wA f := fun h => hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hfm, hiso, h⟩)
          simp [hfm, hiso, hni]
        · simp [hfm, hiso]
      · simp [hfm]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have hni := (Finset.mem_filter.mp hf).2.2.2.2
      simp [hni]
  have hrhs_act : (∑ p ∈ rhsGood,
        (if fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
            (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) then
          fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1
        else 0) *
        (if hf : fpfMatches (mixedColor wE) p.2 then
          if noIntraMixed wE p.2 ∧ P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
            fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
          else 0
        else 0)) =
      ∑ p ∈ rhsActive,
        (fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1) *
        (if hf : fpfMatches (mixedColor wE) p.2 then
          if P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
            fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
          else 0
        else 0) := by
    trans ∑ p ∈ rhsActive,
        (if fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
            (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val) then
          fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 *
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1
        else 0) *
        (if hf : fpfMatches (mixedColor wE) p.2 then
          if noIntraMixed wE p.2 ∧ P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 hf)) then
            fpfCrossWeight (nativeQ q) (mixedColor wE) p.2
          else 0
        else 0)
    · symm
      refine Finset.sum_subset (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.2.2⟩)
        fun p hp hp_not => ?_
      have hni2 := (Finset.mem_filter.mp hp).2
      by_cases h1 : fpfMatches (fun i => mixedColor wsM (embI i)) p.1 ∧
          (∀ i : Fin Oᶜ.card, mixedSlotOf wsM (embI (p.1.val i)).val ≠ mixedSlotOf wsM (embI i).val)
      · by_cases h2 : fpfMatches (mixedColor wE) p.2
        · exfalso; exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2, h2, hni2⟩)
        · simp [h2]
      · simp [h1]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h1n, h2m, h2n⟩ := (Finset.mem_filter.mp hp).2
      simp [h1m, h1n, h2m, h2n]
  rw [hlhs_act, hrhs_act]
  symm
  -- Helper: `embExt` maps `bPosEmb wE j` to `bExtPosEmb wsL wsM wsR (j.cast _)`!
  have hembExt_bPos : ∀ j : Fin (bCount wE),
      embExt (bPosEmb wE j) = bExtPosEmb wsL wsM wsR (j.cast (bCount_append_inl wsL wsR m)) := by
    -- Both sides are strictly monotone maps `Fin (bCount wE) → Fin (mixedLen wA)` with the SAME range `bExtPosSet`!
    have hrange_eq : Finset.univ.image (fun j : Fin (bCount wE) => embExt (bPosEmb wE j)) =
        bExtPosSet wsL wsM wsR := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have hcolE : mixedColor wE (bPosEmb wE j) = 1 := bPosEmb_color wE j
        have hcolA : mixedColor wA (embExt (bPosEmb wE j)) = 1 := (hembExt_col _).trans hcolE
        have hnotmid : ¬ isInMid nL nM (embExt (bPosEmb wE j)) := by
          rw [hembExt_mid_iff]
          rintro ⟨h1, h2⟩
          have hc0 : mixedColor wE (bPosEmb wE j) = 0 := by
            rw [mixedColor_append_right wsL _ _ h1]
            change (if h : (bPosEmb wE j).val - nL < m then (0 : Fin 2) else _) = 0
            rw [dif_pos (by omega)]
          rw [hc0] at hcolE; exact absurd hcolE (by decide)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotmid, hcolA⟩
      · intro hx
        have hnotmid := (Finset.mem_filter.mp hx).2.1
        have hcolA := (Finset.mem_filter.mp hx).2.2
        have hnotI : ¬ (∃ i : Fin Oᶜ.card, embInt i = x) := fun ⟨i, hi⟩ => hnotmid (hi ▸ hmid_in (embI i))
        obtain ⟨k, hk⟩ := (hmem_ext_iff x).mpr hnotI
        have hcolE : mixedColor wE k = 1 := by rw [← hembExt_col, hk]; exact hcolA
        obtain ⟨j, hj⟩ := (mem_range_bPosEmb_iff wE k).mpr hcolE
        exact ⟨j, by rw [hj, hk]⟩
    -- Uniqueness of strictly monotone enumeration of `bExtPosSet`!
    let f1 : Fin (bCount (wsL ++ wsR)) ↪o Fin (mixedLen wA) :=
      OrderEmbedding.ofStrictMono
        (fun i => embExt (bPosEmb wE (i.cast (bCount_append_inl wsL wsR m).symm)))
        (fun a b hab => embExt.strictMono ((bPosEmb wE).strictMono (show a.cast _ < b.cast _ from hab)))
    have hEq_emb : ⇑f1 = ⇑(bExtPosEmb wsL wsM wsR) := by
      unfold bExtPosEmb
      exact Finset.orderEmbOfFin_unique (card_bExtPosSet wsL wsM wsR)
        (fun i => by rw [← hrange_eq]; exact Finset.mem_image.mpr ⟨i.cast _, Finset.mem_univ _, rfl⟩)
        f1.strictMono
    intro j
    have := congrFun hEq_emb (j.cast (bCount_append_inl wsL wsR m))
    simpa [f1] using this
  -- Bijection `liftPair : rhsActive → lhsActive`!
  refine Finset.sum_nbij liftPair (fun p hp => ?_) (fun p₁ _ p₂ _ h => hlift_inj h) (fun f hf => ?_) (fun p hp => ?_)
  · -- Maps `rhsActive` into `lhsActive`
    obtain ⟨h1m, h1n, h2m, h2n⟩ := (Finset.mem_filter.mp hp).2
    have ho : openSet (liftPair p) = O := by
      ext u
      simp only [openSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ O
      · rw [iff_true_intro hu, iff_true]
        have huS : u ∈ (O : Set (Fin nM)) := Finset.mem_coe.mpr hu
        rw [← Finset.range_orderEmbOfFin O rfl] at huS
        obtain ⟨j, hj⟩ := Set.mem_range.mp huS
        let k : Fin (mixedLen wE) := ⟨nL + j.val, lt_of_lt_of_eq (by have := j.isLt; omega) hLE.symm⟩
        have hk_emb : embExt k = midPos u := by
          apply Fin.ext; change (embExtFun k).val = nL + u.val
          dsimp only [embExtFun, k]; rw [dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
          have hj' : (⟨nL + j.val - nL, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [hj', hj]
        rw [← hk_emb, hlift_ext, hembExt_mid_iff]
        rintro ⟨ha, hb⟩
        have hs1 := hembExt_slot_M k (Nat.le_add_right _ _) (by have := j.isLt; dsimp only [k]; omega)
        have hs2 := hembExt_slot_M (p.2.val k) ha hb
        exact h2n k (hs2.trans hs1.symm)
      · rw [iff_false_intro hu, iff_false, not_not]
        have huC := Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)
        rw [← Finset.range_orderEmbOfFin Oᶜ rfl] at huC
        obtain ⟨i, hi⟩ := Set.mem_range.mp huC
        have hi_emb : embInt i = midPos u := by rw [← hi]; rfl
        rw [← hi_emb, hlift_int]
        exact hmid_in _
    have hfm : fpfMatches (mixedColor wA) (liftPair p) := by
      intro x
      by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
      · obtain ⟨i, rfl⟩ := hI; rw [hlift_int, hembInt_col, hembInt_col]; exact h1m i
      · obtain ⟨k, rfl⟩ := (hmem_ext_iff x).mpr hI; rw [hlift_ext, hembExt_col, hembExt_col]; exact h2m k
    have hiso : bIsolated wsL wsM wsR (liftPair p) := by
      intro x hxmid hcol1
      have hI : ∃ i : Fin Oᶜ.card, embInt i = x := by
        rw [hmem_int_iff]; refine ⟨hxmid, Finset.mem_compl.mpr fun huO => ?_⟩
        have hcol0 := hO_col _ huO
        have hmid_eq : midPos ⟨x.val - nL, by have := hxmid.1; have := hxmid.2; omega⟩ = x :=
          Fin.ext (by dsimp only [midPos]; have := hxmid.1; omega)
        rw [← hmid_eq, hmid_col] at hcol1
        rw [hcol0] at hcol1; exact absurd hcol1 (by decide)
      obtain ⟨i, rfl⟩ := hI; rw [hlift_int]; exact hmid_in _
    have hni : noIntraMixed wA (liftPair p) := by
      intro x
      by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
      · obtain ⟨i, rfl⟩ := hI
        rw [hlift_int]
        change mixedSlotOf wA (midPos (embI (p.1.val i))).val ≠ mixedSlotOf wA (midPos (embI i)).val
        rw [hmid_slot, hmid_slot]
        intro hEq; exact h1n i (by omega)
      · obtain ⟨k, rfl⟩ := (hmem_ext_iff x).mpr hI
        rw [hlift_ext]
        have hne := h2n k
        by_cases hk1 : k.val < nL
        · have hsA1 := hembExt_slot_L k hk1
          have hlt1 : mixedSlotOf wA (embExt k).val < wsL.length := by
            rw [hsA1]; change mixedSlotOf (wsL ++ Sum.inl m :: wsR) k.val < _
            rw [mixedSlotOf_append_left wsL _ hk1]; exact mixedSlotOf_lt wsL hk1
          by_cases hp1 : (p.2.val k).val < nL
          · rw [hsA1, hembExt_slot_L _ hp1]; exact hne
          · have hge2 : wsL.length ≤ mixedSlotOf wA (embExt (p.2.val k)).val := by
              by_cases hp2 : (p.2.val k).val < nL + m
              · have hm := (hembExt_mid_iff (p.2.val k)).mpr ⟨le_of_not_gt hp1, hp2⟩
                have hpos : embExt (p.2.val k) = midPos ⟨(embExt (p.2.val k)).val - nL, by have := hm.1; have := hm.2; omega⟩ :=
                  Fin.ext (by dsimp only [midPos]; have := hm.1; omega)
                rw [hpos, hmid_slot]; omega
              · rw [(hembExt_slot_R _ (le_of_not_gt hp2)).1]; omega
            omega
        · by_cases hk2 : k.val < nL + m
          · -- `k` is in `Sum.inl m`, so `p.2.val k` is NOT in `Sum.inl m` (by `h2n`)!
            have hm := (hembExt_mid_iff k).mpr ⟨le_of_not_gt hk1, hk2⟩
            have hpos : embExt k = midPos ⟨(embExt k).val - nL, by have := hm.1; have := hm.2; omega⟩ :=
              Fin.ext (by dsimp only [midPos]; have := hm.1; omega)
            have hmid_bd : wsL.length ≤ mixedSlotOf wA (embExt k).val ∧
                mixedSlotOf wA (embExt k).val < wsL.length + wsM.length := by
              rw [hpos, hmid_slot]
              have hlt := mixedSlotOf_lt wsM (by have := hm.1; have := hm.2; omega : (embExt k).val - nL < nM)
              dsimp only [midPos]
              omega
            by_cases hp1 : (p.2.val k).val < nL
            · have hlt : mixedSlotOf wA (embExt (p.2.val k)).val < wsL.length := by
                rw [hembExt_slot_L _ hp1]
                change mixedSlotOf (wsL ++ Sum.inl m :: wsR) _ < _
                rw [mixedSlotOf_append_left wsL _ hp1]; exact mixedSlotOf_lt wsL hp1
              omega
            · by_cases hp2 : (p.2.val k).val < nL + m
              · exfalso
                exact hne ((hembExt_slot_M _ (le_of_not_gt hp1) hp2).trans
                  (hembExt_slot_M k (le_of_not_gt hk1) hk2).symm)
              · rw [(hembExt_slot_R _ (le_of_not_gt hp2)).1]; omega
          · have hR1 := hembExt_slot_R k (le_of_not_gt hk2)
            by_cases hp1 : (p.2.val k).val < nL
            · have hlt : mixedSlotOf wA (embExt (p.2.val k)).val < wsL.length := by
                rw [hembExt_slot_L _ hp1]
                change mixedSlotOf (wsL ++ Sum.inl m :: wsR) _ < _
                rw [mixedSlotOf_append_left wsL _ hp1]; exact mixedSlotOf_lt wsL hp1
              rw [hR1.1]; omega
            · by_cases hp2 : (p.2.val k).val < nL + m
              · have hm := (hembExt_mid_iff (p.2.val k)).mpr ⟨le_of_not_gt hp1, hp2⟩
                have hpos : embExt (p.2.val k) = midPos ⟨(embExt (p.2.val k)).val - nL, by have := hm.1; have := hm.2; omega⟩ :=
                  Fin.ext (by dsimp only [midPos]; have := hm.1; omega)
                rw [hpos, hmid_slot, hR1.1]
                have hlt := mixedSlotOf_lt wsM (by have := hm.1; have := hm.2; omega : (embExt (p.2.val k)).val - nL < nM)
                dsimp only [midPos]
                omega
              · have hR2 := hembExt_slot_R _ (le_of_not_gt hp2)
                rw [hR1.1, hR2.1]; rw [hR1.2, hR2.2] at hne; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hfm, hiso, hni⟩
  · -- Surjective onto `lhsActive`
    obtain ⟨ho, hfm, hiso, hni⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    have hf_pres_int : ∀ i : Fin Oᶜ.card, ∃ j : Fin Oᶜ.card, embInt j = f.val (embInt i) := by
      intro i
      have hu_not : embI i ∉ openSet f := by
        rw [ho]; exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Oᶜ rfl i)
      have hmid_f : isInMid nL nM (f.val (embInt i)) := by
        by_contra hnot; exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      rw [hmem_int_iff]
      refine ⟨hmid_f, Finset.mem_compl.mpr fun huO => ?_⟩
      have huO' : (⟨(f.val (embInt i)).val - nL, by have := hmid_f.1; have := hmid_f.2; omega⟩ : Fin nM) ∈ openSet f := by
        rwa [ho]
      have hnot := (Finset.mem_filter.mp huO').2
      have hpos : midPos ⟨(f.val (embInt i)).val - nL, by have := hmid_f.1; have := hmid_f.2; omega⟩ =
          f.val (embInt i) := Fin.ext (by dsimp only [midPos]; have := hmid_f.1; omega)
      rw [hpos, f.property.1] at hnot
      exact hnot (hmid_in _)
    have hf_pres_ext : ∀ k : Fin (mixedLen wE), ∃ l : Fin (mixedLen wE), embExt l = f.val (embExt k) := by
      intro k
      rw [hmem_ext_iff]
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hf_pres_int i
      rw [hi, f.property.1] at hj
      exact hdisj_EI k j hj.symm
    let p1 : FpfInvolution Oᶜ.card :=
      ⟨fun i => (hf_pres_int i).choose,
       ⟨fun i => embInt.injective (by rw [(hf_pres_int _).choose_spec, (hf_pres_int i).choose_spec, f.property.1]),
        fun i h => f.property.2 (embInt i) (by have h1 := congrArg embInt h; rwa [(hf_pres_int i).choose_spec] at h1)⟩⟩
    let p2 : FpfInvolution (mixedLen wE) :=
      ⟨fun k => (hf_pres_ext k).choose,
       ⟨fun k => embExt.injective (by rw [(hf_pres_ext _).choose_spec, (hf_pres_ext k).choose_spec, f.property.1]),
        fun k h => f.property.2 (embExt k) (by have h1 := congrArg embExt h; rwa [(hf_pres_ext k).choose_spec] at h1)⟩⟩
    have hp_eq : liftPair (p1, p2) = f := by
      apply Subtype.ext; funext x
      by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
      · obtain ⟨i, rfl⟩ := hI; rw [hlift_int]; exact (hf_pres_int i).choose_spec
      · obtain ⟨k, rfl⟩ := (hmem_ext_iff x).mpr hI; rw [hlift_ext]; exact (hf_pres_ext k).choose_spec
    refine ⟨(p1, p2), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩), hp_eq⟩
    · intro i
      change mixedColor wsM (embI (p1.val i)) = mixedColor wsM (embI i)
      rw [← hembInt_col, ← hembInt_col, (hf_pres_int i).choose_spec]; exact hfm (embInt i)
    · intro i hEq
      have h1 := hni (embInt i)
      rw [← (hf_pres_int i).choose_spec] at h1
      change mixedSlotOf wA (midPos (embI (p1.val i))).val ≠ mixedSlotOf wA (midPos (embI i)).val at h1
      rw [hmid_slot, hmid_slot] at h1
      exact h1 (by change wsL.length + mixedSlotOf wsM (embI (p1.val i)).val = wsL.length + mixedSlotOf wsM (embI i).val; rw [hEq])
    · intro k; rw [← hembExt_col, ← hembExt_col, (hf_pres_ext k).choose_spec]; exact hfm (embExt k)
    · intro k hEq
      by_cases hk1 : k.val < nL
      · have hp1 : (p2.val k).val < nL := by
          by_contra hge
          have h1 : mixedSlotOf wE k.val < wsL.length := by
            change mixedSlotOf (wsL ++ Sum.inl m :: wsR) k.val < _
            rw [mixedSlotOf_append_left wsL _ hk1]; exact mixedSlotOf_lt wsL hk1
          have h2 : wsL.length ≤ mixedSlotOf wE (p2.val k).val := by
            have := le_of_not_gt hge
            have hkp : (p2.val k).val = nL + ((p2.val k).val - nL) := by omega
            change wsL.length ≤ mixedSlotOf (wsL ++ Sum.inl m :: wsR) (p2.val k).val
            rw [hkp, mixedSlotOf_append_right wsL]; omega
          change mixedSlotOf wE (p2.val k).val = mixedSlotOf wE k.val at hEq
          omega
        have h1 := hni (embExt k)
        rw [← (hf_pres_ext k).choose_spec, hembExt_slot_L _ hk1, hembExt_slot_L _ hp1] at h1
        exact h1 hEq
      · by_cases hk2 : k.val < nL + m
        · -- `k` is in `Sum.inl m`, so `embExt k = midPos u` with `u ∈ O`, so `f (embExt k)` is NOT in `mid`!
          have hm := (hembExt_mid_iff k).mpr ⟨le_of_not_gt hk1, hk2⟩
          have hp2 : nL ≤ (p2.val k).val ∧ (p2.val k).val < nL + m := by
            have hs1 := hembExt_slot_M k (le_of_not_gt hk1) hk2
            change mixedSlotOf wE (p2.val k).val = mixedSlotOf wE k.val at hEq
            rw [hs1] at hEq
            by_cases hp1 : (p2.val k).val < nL
            · have hlt : mixedSlotOf wE (p2.val k).val < wsL.length := by
                change mixedSlotOf (wsL ++ Sum.inl m :: wsR) _ < _
                rw [mixedSlotOf_append_left wsL _ hp1]; exact mixedSlotOf_lt wsL hp1
              omega
            · by_cases hp2' : (p2.val k).val < nL + m
              · exact ⟨le_of_not_gt hp1, hp2'⟩
              · rw [(hembExt_slot_R _ (le_of_not_gt hp2')).2] at hEq; omega
          have hmid_f : isInMid nL nM (f.val (embExt k)) := by
            rw [← (hf_pres_ext k).choose_spec]; exact (hembExt_mid_iff _).mpr hp2
          let u : Fin nM := embO ⟨k.val - nL, by omega⟩
          have huO : u ∈ openSet f := ho.symm ▸ Finset.orderEmbOfFin_mem O rfl _
          have hk_pos : embExt k = midPos u := by
            apply Fin.ext; change (embExtFun k).val = nL + u.val
            dsimp only [embExtFun]; rw [dif_neg hk1, dif_pos hk2]
          rw [hk_pos] at hmid_f
          exact (Finset.mem_filter.mp huO).2 hmid_f
        · have hR1 := hembExt_slot_R k (le_of_not_gt hk2)
          change mixedSlotOf wE (p2.val k).val = mixedSlotOf wE k.val at hEq
          have hp2 : nL + m ≤ (p2.val k).val := by
            by_contra hlt
            by_cases hp1 : (p2.val k).val < nL
            · have h1 : mixedSlotOf wE (p2.val k).val < wsL.length := by
                change mixedSlotOf (wsL ++ Sum.inl m :: wsR) _ < _
                rw [mixedSlotOf_append_left wsL _ hp1]; exact mixedSlotOf_lt wsL hp1
              rw [hR1.2] at hEq; omega
            · rw [hembExt_slot_M _ (le_of_not_gt hp1) (lt_of_not_ge hlt), hR1.2] at hEq; omega
          have hR2 := hembExt_slot_R _ hp2
          have h1 := hni (embExt k)
          rw [← (hf_pres_ext k).choose_spec, hR1.1, hR2.1] at h1
          rw [hR1.2, hR2.2] at hEq
          exact h1 (by omega)
  · -- Exact weight & predicate agreement at `p ∈ rhsActive`!
    obtain ⟨h1m, h1n, h2m, h2n⟩ := (Finset.mem_filter.mp hp).2
    let f := liftPair p
    have hfm : fpfMatches (mixedColor wA) f := fun x => by
      by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
      · obtain ⟨i, rfl⟩ := hI; rw [hlift_int, hembInt_col, hembInt_col]; exact h1m i
      · obtain ⟨k, rfl⟩ := (hmem_ext_iff x).mpr hI; rw [hlift_ext, hembExt_col, hembExt_col]; exact h2m k
    have hiso : bIsolated wsL wsM wsR f := fun x hxmid hcol1 => by
      have hI : ∃ i : Fin Oᶜ.card, embInt i = x := by
        rw [hmem_int_iff]; refine ⟨hxmid, Finset.mem_compl.mpr fun huO => ?_⟩
        have hmid_eq : midPos ⟨x.val - nL, by have := hxmid.1; have := hxmid.2; omega⟩ = x :=
          Fin.ext (by dsimp only [midPos]; have := hxmid.1; omega)
        rw [← hmid_eq, hmid_col, hO_col _ huO] at hcol1; exact absurd hcol1 (by decide)
      obtain ⟨i, rfl⟩ := hI; rw [hlift_int]; exact hmid_in _
    rw [dif_pos h2m, dif_pos hfm, dif_pos hiso]
    -- Step 1: `bRestrictionExt wsL wsM wsR f hfm hiso = castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 h2m)`!
    have hB_eq : bRestrictionExt wsL wsM wsR f hfm hiso =
        castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 h2m) := by
      apply Subtype.ext; funext i
      apply (bExtPosEmb wsL wsM wsR).injective
      rw [bExtPosEmb_bRestrictionExt, castFpf_apply,
        ← hembExt_bPos ((bRestriction wE p.2 h2m).val (i.cast (bCount_append_inl wsL wsR m).symm)),
        bPosEmb_bRestriction, ← hlift_ext]
      have h := hembExt_bPos (i.cast (bCount_append_inl wsL wsR m).symm)
      have h' : bExtPosEmb wsL wsM wsR i = embExt (bPosEmb wE (i.cast (bCount_append_inl wsL wsR m).symm)) := by
        simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using h.symm
      exact congrArg (liftPair p).val h'
    rw [hB_eq]
    by_cases hP : P (castFpf (bCount_append_inl wsL wsR m) (bRestriction wE p.2 h2m))
    · rw [if_pos hP, if_pos hP]
      -- Step 2: Factor `fpfCrossWeight (nativeQ q) (mixedColor wA) f` into the 3 exact pieces:
      -- (int × int), (int × ext) + (ext × int) = (int × open), and (ext × ext)!
      let intSet : Finset (Fin (mixedLen wA)) := Finset.univ.image embInt
      let extSet : Finset (Fin (mixedLen wA)) := Finset.univ.image embExt
      have hdisj_sets : Disjoint intSet extSet := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        exact hdisj_EI k i hk
      have hunion_sets : intSet ∪ extSet = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, intSet, extSet, Finset.mem_image, true_and]
        by_cases hI : ∃ i : Fin Oᶜ.card, embInt i = x
        · exact Or.inl hI
        · exact Or.inr ((hmem_ext_iff x).mpr hI)
      have hsplit_all : fpfCrossWeight (nativeQ q) (mixedColor wA) f =
          (∏ x ∈ intSet, ∏ y ∈ intSet, if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) *
          ((∏ x ∈ intSet, ∏ y ∈ extSet, if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) *
           (∏ x ∈ extSet, ∏ y ∈ intSet, if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1)) *
          (∏ x ∈ extSet, ∏ y ∈ extSet, if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) := by
        unfold fpfCrossWeight
        rw [← hunion_sets, Finset.prod_union hdisj_sets]
        simp_rw [Finset.prod_union hdisj_sets, Finset.prod_mul_distrib]
        ring
      rw [hsplit_all]
      -- Piece 1: `int × int` = `fpfCrossWeight (nativeQ q) (mixedColor wsM ∘ embI) p.1`
      have hP1 : (∏ x ∈ intSet, ∏ y ∈ intSet,
            if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
          fpfCrossWeight (nativeQ q) (fun i => mixedColor wsM (embI i)) p.1 := by
        unfold intSet fpfCrossWeight
        rw [Finset.prod_image (fun _ _ _ _ h => embInt.injective h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_image (fun _ _ _ _ h => embInt.injective h)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hlift_int, hlift_int, hembInt_col, hembInt_col]
        simp only [embInt.lt_iff_lt]
      -- Piece 3: `ext × ext` = `fpfCrossWeight (nativeQ q) (mixedColor wE) p.2`
      have hP3 : (∏ x ∈ extSet, ∏ y ∈ extSet,
            if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
          fpfCrossWeight (nativeQ q) (mixedColor wE) p.2 := by
        unfold extSet fpfCrossWeight
        rw [Finset.prod_image (fun _ _ _ _ h => embExt.injective h)]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Finset.prod_image (fun _ _ _ _ h => embExt.injective h)]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [hlift_ext, hlift_ext, hembExt_col, hembExt_col]
        simp only [embExt.lt_iff_lt]
      -- Piece 2: `(int × ext) * (ext × int)` = `∏ i, ∏ u ∈ O, if embI i < u < embI (p.1 i) then nativeQ q (col i) 0 else 1`!
      have hP2 : (∏ x ∈ intSet, ∏ y ∈ extSet,
            if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) *
          (∏ x ∈ extSet, ∏ y ∈ intSet,
            if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
          ∏ i : Fin Oᶜ.card, ∏ u ∈ O,
            if embI i < u ∧ u < embI (p.1.val i) then nativeQ q (mixedColor wsM (embI i)) 0 else 1 := by
        -- Reindex `ext × int` by `y' = f x` (so `x = f y'`, `x < y < f x < f y` becomes `f y' < y < y' < f y`)
        have hEI : (∏ x ∈ extSet, ∏ y ∈ intSet,
              if x < y ∧ y < f.val x ∧ f.val x < f.val y then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
            ∏ x ∈ intSet, ∏ y ∈ extSet,
              if f.val y < x ∧ x < y ∧ y < f.val x then nativeQ q (mixedColor wA x) (mixedColor wA y) else 1 := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun x _ => ?_
          unfold extSet
          rw [Finset.prod_image (fun _ _ _ _ h => embExt.injective h),
              Finset.prod_image (fun _ _ _ _ h => embExt.injective h)]
          let e2 : Fin (mixedLen wE) ≃ Fin (mixedLen wE) := ⟨p.2.val, p.2.val, p.2.property.1, p.2.property.1⟩
          refine Fintype.prod_equiv e2 _ _ fun k => ?_
          change (if embExt k < x ∧ x < f.val (embExt k) ∧ f.val (embExt k) < f.val x then
              nativeQ q (mixedColor wA (embExt k)) (mixedColor wA x) else 1) =
            (if f.val (embExt (p.2.val k)) < x ∧ x < embExt (p.2.val k) ∧ embExt (p.2.val k) < f.val x then
              nativeQ q (mixedColor wA x) (mixedColor wA (embExt (p.2.val k))) else 1)
          rw [hlift_ext, hlift_ext, p.2.property.1]
          have hcol_symm : nativeQ q (mixedColor wA (embExt k)) (mixedColor wA x) =
              nativeQ q (mixedColor wA x) (mixedColor wA (embExt (p.2.val k))) := by
            rw [← hlift_ext, hfm (embExt k)]; exact nativeQ_symm q _ _
          rw [hcol_symm]
        rw [hEI, ← Finset.prod_mul_distrib]
        unfold intSet
        rw [Finset.prod_image (fun _ _ _ _ h => embInt.injective h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_mul_distrib]
        unfold extSet
        rw [Finset.prod_image (fun _ _ _ _ h => embExt.injective h)]
        -- Only `k` in `[nL, nL + m)` (corresponding to `u ∈ O`) can lie strictly between `embInt i` and `f (embInt i)`!
        let openK : Finset (Fin (mixedLen wE)) := Finset.univ.filter fun k => nL ≤ k.val ∧ k.val < nL + m
        rw [← Finset.prod_subset (Finset.subset_univ openK) (fun k _ hk => ?_)]
        · -- Biject `openK` with `O` via `k ↦ embO ⟨k - nL, _⟩`!
          refine Finset.prod_nbij (fun k => if h : nL ≤ k.val ∧ k.val < nL + m then embO ⟨k.val - nL, by omega⟩ else ⟨0, by have := (embI i).isLt; omega⟩)
            (fun k hk => by
              have h := (Finset.mem_filter.mp hk).2
              dsimp only; rw [dif_pos h]; exact Finset.orderEmbOfFin_mem O rfl _)
            (fun k₁ hk₁ k₂ hk₂ hEq => by
              have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
              dsimp only at hEq; rw [dif_pos h1, dif_pos h2] at hEq
              have h3 := congrArg Fin.val (embO.injective hEq); dsimp only at h3
              exact Fin.ext (by omega))
            (fun u hu => by
              have hu' : u ∈ (O : Set (Fin nM)) := hu
              rw [← Finset.range_orderEmbOfFin O rfl] at hu'
              obtain ⟨j, hj⟩ := Set.mem_range.mp hu'
              let k : Fin (mixedLen wE) := ⟨nL + j.val, lt_of_lt_of_eq (by have := j.isLt; omega) hLE.symm⟩
              have hk : nL ≤ k.val ∧ k.val < nL + m := ⟨Nat.le_add_right _ _, by have := j.isLt; dsimp only [k]; omega⟩
              refine ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), ?_⟩
              dsimp only; rw [dif_pos hk]
              have hj' : (⟨k.val - nL, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only [k]; omega)
              rw [hj', hj])
            fun k hk => ?_
          have hkm := (Finset.mem_filter.mp hk).2
          dsimp only; rw [dif_pos hkm]
          let u : Fin nM := embO ⟨k.val - nL, by omega⟩
          have hemb_k : embExt k = midPos u := by
            apply Fin.ext; change (embExtFun k).val = nL + u.val
            dsimp only [embExtFun]; rw [dif_neg (by omega), dif_pos hkm.2]
          have hcol_k : mixedColor wA (embExt k) = 0 := by
            rw [hemb_k, hmid_col]; exact hO_col u (Finset.orderEmbOfFin_mem O rfl _)
          have hfk_out : ¬ isInMid nL nM (f.val (embExt k)) := by
            rw [hlift_ext, hembExt_mid_iff]
            rintro ⟨ha, hb⟩
            exact h2n k ((hembExt_slot_M _ ha hb).trans (hembExt_slot_M k hkm.1 hkm.2).symm)
          -- Compare `embInt i < midPos u < embInt (p.1 i)` with `embI i < u < embI (p.1 i)`!
          rw [hlift_int, hcol_k, hemb_k, hembInt_col]
          have hlt1 : embInt i < midPos u ↔ embI i < u := by
            change nL + (embI i).val < nL + u.val ↔ (embI i).val < u.val; omega
          have hlt2 : midPos u < embInt (p.1.val i) ↔ u < embI (p.1.val i) := by
            change nL + u.val < nL + (embI (p.1.val i)).val ↔ u.val < (embI (p.1.val i)).val; omega
          have hfk_cases : f.val (midPos u) < embInt i ∨ embInt (p.1.val i) < f.val (midPos u) := by
            rw [← hemb_k]
            dsimp only [isInMid] at hfk_out
            have h1 := hmid_in (embI i)
            have h2 := hmid_in (embI (p.1.val i))
            change (f.val (embExt k)).val < nL + (embI i).val ∨ nL + (embI (p.1.val i)).val < (f.val (embExt k)).val
            have hi_lt := (embI i).isLt; have hp_lt := (embI (p.1.val i)).isLt
            omega
          by_cases hmid_u : embI i < u ∧ u < embI (p.1.val i)
          · rw [if_pos hmid_u]
            rcases hfk_cases with hlt | hgt
            · have hnot : ¬ (embInt (p.1.val i) < f.val (midPos u)) := fun h =>
                absurd (lt_trans (hlt1.mpr hmid_u.1) (hlt2.mpr hmid_u.2)) (not_lt.mpr (le_of_lt (lt_trans h hlt)))
              rw [if_neg (fun h => hnot h.2.2), if_pos ⟨hlt, hlt1.mpr hmid_u.1, hlt2.mpr hmid_u.2⟩, one_mul]
            · have hnot : ¬ (f.val (midPos u) < embInt i) := fun h =>
                absurd (lt_trans (hlt1.mpr hmid_u.1) (hlt2.mpr hmid_u.2)) (not_lt.mpr (le_of_lt (lt_trans hgt h)))
              rw [if_pos ⟨hlt1.mpr hmid_u.1, hlt2.mpr hmid_u.2, hgt⟩, if_neg (fun h => hnot h.1), mul_one]
          · rw [if_neg hmid_u]
            have h1 : ¬ (embInt i < midPos u ∧ midPos u < embInt (p.1.val i) ∧ embInt (p.1.val i) < f.val (midPos u)) :=
              fun h => hmid_u ⟨hlt1.mp h.1, hlt2.mp h.2.1⟩
            have h2 : ¬ (f.val (midPos u) < embInt i ∧ embInt i < midPos u ∧ midPos u < embInt (p.1.val i)) :=
              fun h => hmid_u ⟨hlt1.mp h.2.1, hlt2.mp h.2.2⟩
            rw [if_neg h1, if_neg h2, mul_one]
        · -- `k ∉ openK` means `embExt k` lies OUTSIDE `[nL, nL + nM)`, so NEVER between `embInt i` and `f (embInt i)`!
          have hnot_open : ¬ (nL ≤ k.val ∧ k.val < nL + m) :=
            fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hnot_mid : ¬ isInMid nL nM (embExt k) := mt (hembExt_mid_iff k).mp hnot_open
          rw [hlift_int]
          have h1 : ¬ (embInt i < embExt k ∧ embExt k < embInt (p.1.val i)) := by
            rintro ⟨ha, hb⟩
            apply hnot_mid
            have ha' : nL + (embI i).val < (embExt k).val := ha
            have hb' : (embExt k).val < nL + (embI (p.1.val i)).val := hb
            have hp_lt := (embI (p.1.val i)).isLt
            exact ⟨by omega, by omega⟩
          rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.2.1, h.2.2⟩), mul_one]
      rw [hP1, hP2, hP3]
    · rw [if_neg hP, if_neg hP, mul_zero]

/-- **Exact evaluation of `openLegWeight q wsM m`:**
for every `q ≥ 0`, every `wsM`, and every `m ≤ mixedLen wsM`,
`qFact q m * openLegWeight q wsM m = synchronizedTrace (nativeQ q) (qHermiteAlg q m * mixedAlg q wsM)`! -/
theorem qFact_mul_openLegWeight_eq_trace (q : ℝ) (wsM : List (ℕ ⊕ Unit)) {m₀ : ℕ}
    (hm₀ : m₀ ≤ mixedLen wsM) :
    qFact q m₀ * openLegWeight q wsM m₀ =
      synchronizedTrace (nativeQ q) (qHermiteAlg (c := 2) q m₀ * mixedAlg q wsM) := by
  have hL : synchronizedTrace (nativeQ q) (qHermiteAlg (c := 2) q m₀ * mixedAlg q wsM) =
      fpfBIsolatedSum q [Sum.inl m₀] wsM [] (fun _ => True) := by
    have h1 : qHermiteAlg (c := 2) q m₀ * mixedAlg q wsM =
        mixedAlg q ([Sum.inl m₀] ++ wsM ++ []) := by
      simp [mixedAlg]
    rw [h1, synchronizedTrace_mixedAlg_eq_fpfMixedWickSum]
    unfold fpfMixedWickSum fpfBIsolatedSum
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : fpfMatches (mixedColor ([Sum.inl m₀] ++ wsM ++ [])) f
    · have hiso : bIsolated [Sum.inl m₀] wsM [] f := by
        intro x _ hx1
        have hfx1 : mixedColor ([Sum.inl m₀] ++ wsM ++ []) (f.val x) = 1 := (hf x).trans hx1
        have hlen : mixedLen ([Sum.inl m₀] ++ wsM ++ []) = m₀ + mixedLen wsM := by
          simp [mixedLen_append, mixedLen]
        have hLM : mixedLen ([Sum.inl m₀] ++ wsM) = m₀ + mixedLen wsM := by simp [mixedLen_append, mixedLen]
        have hge : m₀ ≤ (f.val x).val := by
          by_contra hlt
          have hc0 : mixedColor ([Sum.inl m₀] ++ wsM ++ []) (f.val x) = 0 := by
            rw [mixedColor_append_left ([Sum.inl m₀] ++ wsM) [] _ (by omega),
              mixedColor_append_left [Sum.inl m₀] wsM _ (by simp [mixedLen]; omega)]
            change (if h : (f.val x).val < m₀ then (0 : Fin 2) else _) = 0
            rw [dif_pos (by omega)]
          rw [hc0] at hfx1; exact absurd hfx1 (by decide)
        have hlt : (f.val x).val < m₀ + mixedLen wsM := lt_of_lt_of_eq (f.val x).isLt hlen
        exact ⟨by simpa [mixedLen] using hge, by simpa [mixedLen] using hlt⟩
      rw [dif_pos hf, dif_pos hiso]
      by_cases hni : noIntraMixed ([Sum.inl m₀] ++ wsM ++ []) f
      · rw [if_pos ⟨hf, hni⟩, if_pos ⟨hni, trivial⟩]
      · rw [if_neg (fun h => hni h.2), if_neg (fun h => hni h.1)]
    · rw [dif_neg hf, if_neg (fun h => hf h.1)]
  rw [hL, fpfBIsolatedSum_eq_sum_openLeg]
  rw [Finset.sum_eq_single m₀]
  · rw [fpfMixedWickSumB_true, ← synchronizedTrace_mixedAlg_eq_fpfMixedWickSum]
    have hm_eq : mixedAlg q ([Sum.inl m₀] ++ Sum.inl m₀ :: []) =
        qHermiteAlg (c := 2) q m₀ * qHermiteAlg (c := 2) q m₀ := by simp [mixedAlg]
    rw [hm_eq, synchronizedTrace_qHermite_orthog (nativeQ q) q (by simp [nativeQ]) m₀ m₀,
      if_pos rfl, mul_comm]
  · intro m _ hne
    rw [fpfMixedWickSumB_true, ← synchronizedTrace_mixedAlg_eq_fpfMixedWickSum]
    have hm_eq : mixedAlg q ([Sum.inl m₀] ++ Sum.inl m :: []) =
        qHermiteAlg (c := 2) q m₀ * qHermiteAlg (c := 2) q m := by simp [mixedAlg]
    rw [hm_eq, synchronizedTrace_qHermite_orthog (nativeQ q) q (by simp [nativeQ]) m₀ m,
      if_neg (Ne.symm hne), mul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀))).elim

/-- Conditional-expectation polynomial `E_A[mixedAlg q wsM]` of degree `≤ mixedLen wsM`. -/
def condExpPoly (q : ℝ) (wsM : List (ℕ ⊕ Unit)) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (mixedLen wsM + 1), openLegWeight q wsM m • qHermitePoly q m

theorem evalPolyA_condExpPoly (q : ℝ) (wsM : List (ℕ ⊕ Unit)) :
    evalPolyA (c := 2) (condExpPoly q wsM) =
      ∑ m ∈ Finset.range (mixedLen wsM + 1), openLegWeight q wsM m • qHermiteAlg (c := 2) q m := by
  unfold condExpPoly evalPolyA
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]
  congr 1
  exact evalPolyA_qHermitePoly q m

theorem integral_qHermite_mul_condExpPoly {lam : ℝ} (hl : 0 < lam) (wsM : List (ℕ ⊕ Unit)) (m₀ : ℕ) :
    (∫ x, (qHermitePoly (canonicalHeatQ lam) m₀).eval x * (condExpPoly (canonicalHeatQ lam) wsM).eval x
      ∂(qLaw hl : Measure ℝ)) =
      synchronizedTrace (nativeQ (canonicalHeatQ lam))
        (qHermiteAlg (c := 2) (canonicalHeatQ lam) m₀ * mixedAlg (canonicalHeatQ lam) wsM) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  -- First show `∫ H_{m₀}(x) H_m(x) dμ = if m₀ = m then qFact q m₀ else 0`
  have horth : ∀ m : ℕ, (∫ x, (qHermitePoly q m₀).eval x * (qHermitePoly q m).eval x ∂(qLaw hl : Measure ℝ)) =
      if m₀ = m then qFact q m₀ else 0 := by
    intro m
    have hae : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
        (qHermitePoly q m₀).eval x * (qHermitePoly q m).eval x =
          (Real.sqrt (qFact q m₀) * Real.sqrt (qFact q m)) *
            (orthoQHermite lam m₀ x * orthoQHermite lam m x) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      rw [qHermitePoly_eval_eq_ortho hl m₀ hx, qHermitePoly_eval_eq_ortho hl m hx]; ring
    rw [integral_congr_ae hae, integral_const_mul, orthoQHermite_orthog hl m₀ m]
    split_ifs with h
    · subst h; rw [mul_one, Real.mul_self_sqrt (qFact_pos hq0.le m₀).le]
    · simp
  have hsum_eval : ∀ x : ℝ, (qHermitePoly q m₀).eval x * (condExpPoly q wsM).eval x =
      ∑ m ∈ Finset.range (mixedLen wsM + 1),
        openLegWeight q wsM m * ((qHermitePoly q m₀).eval x * (qHermitePoly q m).eval x) := by
    intro x
    unfold condExpPoly
    rw [Polynomial.eval_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_smul, smul_eq_mul]; ring
  change (∫ x, (qHermitePoly q m₀).eval x * (condExpPoly q wsM).eval x ∂(qLaw hl : Measure ℝ)) = _
  simp_rw [hsum_eval]
  rw [integral_finset_sum (Finset.range (mixedLen wsM + 1))
    (f := fun m x => openLegWeight q wsM m * ((qHermitePoly q m₀).eval x * (qHermitePoly q m).eval x))
    (fun m _ => qLaw_integrable_of_continuousOn hl
      (continuous_const.mul ((Polynomial.continuous _).mul (Polynomial.continuous _))).continuousOn)]
  simp_rw [integral_const_mul, horth]
  by_cases hm₀ : m₀ ≤ mixedLen wsM
  · rw [Finset.sum_eq_single m₀]
    · rw [if_pos rfl, mul_comm]; exact qFact_mul_openLegWeight_eq_trace q wsM hm₀
    · intro m _ hne; rw [if_neg (Ne.symm hne), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀))).elim
  · have hzeroL : (∑ m ∈ Finset.range (mixedLen wsM + 1),
        openLegWeight q wsM m * if m₀ = m then qFact q m₀ else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hlt : m < mixedLen wsM + 1 := Finset.mem_range.mp hm
      rw [if_neg (by omega), mul_zero]
    rw [hzeroL]
    symm
    change synchronizedTrace (nativeQ q) (mixedAlg q (Sum.inl m₀ :: wsM)) = 0
    rw [synchronizedTrace_mixedAlg_eq_fpfMixedWickSum]
    unfold fpfMixedWickSum
    refine Finset.sum_eq_zero fun f _ => if_neg fun ⟨_, hni⟩ => ?_
    have hlen : mixedLen (Sum.inl m₀ :: wsM) = m₀ + mixedLen wsM := rfl
    -- Every `i < m₀` maps under `f` into `[m₀, m₀ + mixedLen wsM)` (otherwise slot 0 pairs with slot 0!)
    let g : Fin m₀ → Fin (mixedLen wsM) := fun i =>
      let pos : Fin (mixedLen (Sum.inl m₀ :: wsM)) := ⟨i.val, lt_of_lt_of_eq (by have := i.isLt; omega) hlen.symm⟩
      have hge : m₀ ≤ (f.val pos).val := by
        by_contra hlt
        have h1 : mixedSlotOf (Sum.inl m₀ :: wsM) pos.val = 0 := by
          change mixedSlotOf (Sum.inl m₀ :: wsM) i.val = 0; simp [mixedSlotOf, i.isLt]
        have h2 : mixedSlotOf (Sum.inl m₀ :: wsM) (f.val pos).val = 0 := by simp [mixedSlotOf, lt_of_not_ge hlt]
        exact hni pos (h2.trans h1.symm)
      ⟨(f.val pos).val - m₀, by have := lt_of_lt_of_eq (f.val pos).isLt hlen; omega⟩
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ hEq
      have hv := congrArg Fin.val hEq
      dsimp only [g] at hv
      have hge1 : m₀ ≤ (f.val ⟨i₁.val, lt_of_lt_of_eq (by have := i₁.isLt; omega) hlen.symm⟩).val := by
        by_contra hlt
        exact hni ⟨i₁.val, lt_of_lt_of_eq (by have := i₁.isLt; omega) hlen.symm⟩
          (by change mixedSlotOf (Sum.inl m₀ :: wsM) _ = mixedSlotOf (Sum.inl m₀ :: wsM) i₁.val
              simp [mixedSlotOf, i₁.isLt, lt_of_not_ge hlt])
      have hge2 : m₀ ≤ (f.val ⟨i₂.val, lt_of_lt_of_eq (by have := i₂.isLt; omega) hlen.symm⟩).val := by
        by_contra hlt
        exact hni ⟨i₂.val, lt_of_lt_of_eq (by have := i₂.isLt; omega) hlen.symm⟩
          (by change mixedSlotOf (Sum.inl m₀ :: wsM) _ = mixedSlotOf (Sum.inl m₀ :: wsM) i₂.val
              simp [mixedSlotOf, i₂.isLt, lt_of_not_ge hlt])
      have hf_eq : f.val ⟨i₁.val, lt_of_lt_of_eq (by have := i₁.isLt; omega) hlen.symm⟩ =
          f.val ⟨i₂.val, lt_of_lt_of_eq (by have := i₂.isLt; omega) hlen.symm⟩ := Fin.ext (by omega)
      have hinj := congrArg f.val hf_eq
      rw [f.property.1, f.property.1] at hinj
      exact Fin.ext (by simpa using congrArg Fin.val hinj)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega

end OpenLegFactorization

end SixBirdsBH.Replica.Gravitational.WallChart
