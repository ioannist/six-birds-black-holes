import SixBirdsBH.Replica.Gravitational.WallChartUniform

/-!
# M4C.1 File 2: Exact Kreweras Zero-Cut & 2/4-Edge Cell-Trace Expansion (`WallPinchCut`)

Establishes the first discriminating test of M4C.1 on the actual three-cell receiver
`(v, u, w) : Fin J₀ × Fin J` with `u ≠ v`, `w ≠ v`, `u ≠ w` (including coincident old labels
`u.1 = v.1`, `v.1 = w.1`, `u.1 = w.1`):

1. **Exact Kreweras zero-cut factorization** (`geodesicWordMeanFlatProb_cutZero_factor`) via
   `krewerasCutZeroEquiv` and `krewerasCutZero_factor` (`WallChartResponseHessAlg`).
2. **Repeated-middle cancellation identity** (`fourEdgeFlatTriple_sub_prod_eq_distinct` and
   `fourEdgeFlatTriple_sub_prod_sub_distinct_norm_le`): for distinct `(v, u, w)` and `p v ≠ 0`,
   the opposite cut `OppCut02` factors as `(p v)⁻¹ * twoEdge(v, u) * twoEdge(v, w)` while
   every other corner identification vanishes (`¬ OppCut02` coincides identically with
   `DistinctCorners`). Comparing `twoEdge(v, u)` and `twoEdge(v, w)` against `p v * p u` and
   `p v * p w` yields `(p v * p u) * (p v * p w) / p v = p u * p v * p w`, canceling the
   disconnected term of `Joint.cumulant`.
3. **Exact 2-edge and 4-edge cell-trace expansions** (`cellProj_twoEdge_trace_expand`,
   `cellProj_fourEdge_trace_expand`, `mass_asBlocks_eq_cellProj_trace`,
   `cross_asBlocks_eq_cellProj_trace`) for arbitrary realized scalar coefficients.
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
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 800000

section KrewerasCut

/-- Public wrapper of the exact zero-cut factorization for `geodesicWordMeanFlatProbPred` via
`krewerasCutZeroEquiv` and `krewerasCutZero_factor`. -/
theorem geodesicWordMeanFlatProb_cutZero_factor {k₁ k₂ J₀ J : ℕ}
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (xs : Fin ((k₁ + 1) + (k₂ + 1)) → Fin J₀ × Fin J)
    (hxs_eq : xs ⟨k₁ + 1, by omega⟩ = xs ⟨0, by omega⟩)
    (hp0 : p (xs ⟨0, by omega⟩) ≠ 0) :
    geodesicWordMeanFlatProbPred p m
      (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs =
    (((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))⁻¹ *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) := by
  have hp0c : ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  suffices hmul : geodesicWordMeanFlatProbPred p m
      (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs *
      ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) =
      geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) by
    calc _ = (geodesicWordMeanFlatProbPred p m _ xs * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) *
              (((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))⁻¹ := by field_simp [hp0c]
      _ = _ := by rw [hmul]; ring
  unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
  simp only [↓reduceIte]
  rw [Finset.sum_mul, Finset.sum_mul_sum]
  let P : RootedCactus ((k₁ + 1 + k₂) + 1) → Prop :=
    fun T => ∃ B ∈ krewerasBlocks T,
      (⟨0, by omega⟩ : Fin ((k₁ + 1 + k₂) + 1)) ∈ B ∧
      (⟨k₁.succ, by omega⟩ : Fin ((k₁ + 1 + k₂) + 1)) ∈ B
  have hsub : (∑ T : RootedCactus ((k₁ + 1 + k₂) + 1),
        (if SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩ then
          cumulantProdFlat J₀ m T (fun i => (xs i).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
        else 0) * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) =
      ∑ T : {T : RootedCactus (k₁.succ + k₂.succ) //
          ∃ B ∈ krewerasBlocks T,
            (⟨0, by omega⟩ : Fin (k₁.succ + k₂.succ)) ∈ B ∧
            (⟨k₁.succ, by omega⟩ : Fin (k₁.succ + k₂.succ)) ∈ B},
        cumulantProdFlat J₀ m T.1 (fun i => (xs i).1) *
        (((krewerasBlocks T.1).map fun B => krewerasBlockWeight p xs B).prod *
          ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) := by
    simp_rw [ite_mul, zero_mul]
    have hP_eq : ∀ T : RootedCactus ((k₁ + 1 + k₂) + 1),
        SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩ ↔ P T := fun _ => Iff.rfl
    simp_rw [hP_eq]
    rw [← Finset.sum_filter]
    trans ∑ T ∈ Finset.univ.filter P,
        cumulantProdFlat J₀ m T (fun i => (xs i).1) *
        (((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod *
          ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun T _ => by ring
    · exact Finset.sum_subtype (Finset.univ.filter P)
        (fun T => Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ T, h⟩⟩) _
  refine hsub.trans ?_
  let e := krewerasCutZeroEquiv (Nat.succ_pos k₁) (Nat.succ_pos k₂)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
  have hfac := krewerasCutZero_factor (Nat.succ_pos k₁) (Nat.succ_pos k₂) p m
    (e.symm (T₁, T₂)) (fun i => (xs i).1) xs hxs_eq
  have happ : e (e.symm (T₁, T₂)) = (T₁, T₂) := e.apply_symm_apply (T₁, T₂)
  have h1 : (e (e.symm (T₁, T₂))).1 = T₁ := congrArg Prod.fst happ
  have h2 : (e (e.symm (T₁, T₂))).2 = T₂ := congrArg Prod.snd happ
  dsimp only at hfac
  rw [hfac.1, hfac.2, h1, h2]
  ring

/-- Single-triple `(v, u, w)` predicate-restricted flat-`κ₂` geodesic four-edge sum matching the
cyclic order `v → u → v → w → v` (`corner0 = v`, `corner1 = u`, `corner2 = v`, `corner3 = w`). -/
def fourEdgeFlatTriplePred {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (Pred : ∀ b₁ b₂ b₃ b₄ : Bool, RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Prop)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h))
    (v u w : Fin J₀ × Fin J) : ℂ :=
  (L₁.map fun e₁ => (L₂.map fun e₂ => (L₃.map fun e₃ => (L₄.map fun e₄ =>
    ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
    ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
    ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
    ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
      geodesicWordMeanFlatProbPred p m (Pred e₁.b e₂.b e₃.b e₄.b)
        (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄)).sum).sum).sum).sum

private theorem list_sum_congr_map {α : Type*} (l : List α) {f g : α → ℂ} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-- For distinct joint cells `(v, u, w)` (including coincident old labels!), every cactus with
`¬ OppCut02` and nonzero Kreweras block weight has all four corners in distinct Kreweras blocks. -/
theorem fourEdgeFlatTriple_notOppCut02_eq_distinct {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) {v u w : Fin J₀ × Fin J}
    (hdist : u ≠ v ∧ w ≠ v ∧ u ≠ w) :
    fourEdgeFlatTriplePred hl hJ p m (fun b₁ b₂ b₃ b₄ T => ¬ OppCut02 b₁ b₂ b₃ b₄ T)
      L₁ L₂ L₃ L₄ v u w =
    fourEdgeFlatTriplePred hl hJ p m DistinctCorners L₁ L₂ L₃ L₄ v u w := by
  unfold fourEdgeFlatTriplePred
  refine list_sum_congr_map L₁ fun e₁ _ => list_sum_congr_map L₂ fun e₂ _ =>
    list_sum_congr_map L₃ fun e₃ _ => list_sum_congr_map L₄ fun e₄ _ => ?_
  refine Finset.sum_congr rfl fun aux₄ _ => congrArg _ <|
    Finset.sum_congr rfl fun aux₃ _ => congrArg _ <|
    Finset.sum_congr rfl fun aux₂ _ => congrArg _ <|
    Finset.sum_congr rfl fun aux₁ _ => congrArg _ ?_
  unfold geodesicWordMeanFlatProbPred
  refine Finset.sum_congr rfl fun T _ => ?_
  have hc := fourEdgeWord_corners hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄
  by_cases h02 : OppCut02 e₁.b e₂.b e₃.b e₄.b T
  · rw [if_neg (not_not.mpr h02), if_neg (fun hd => hd.2.1 h02)]
  · rw [if_pos h02]
    by_cases hd : DistinctCorners e₁.b e₂.b e₃.b e₄.b T
    · rw [if_pos hd]
    · rw [if_neg hd]
      unfold DistinctCorners at hd
      have hzero : ∃ i j : Fin (fourEdgeLen e₁.b e₂.b e₃.b e₄.b + 1),
          SameKreweras T i j ∧
            fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄ i ≠
            fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄ j := by
        by_contra hnone
        push_neg at hnone
        apply hd
        refine ⟨?_, h02, ?_, ?_, ?_, ?_⟩
        · intro h01; exact hdist.1.symm (hc.1.symm.trans ((hnone _ _ h01).trans hc.2.1))
        · intro h03; exact hdist.2.1.symm (hc.1.symm.trans ((hnone _ _ h03).trans hc.2.2.2))
        · intro h12; exact hdist.1 (hc.2.1.symm.trans ((hnone _ _ h12).trans hc.2.2.1))
        · intro h13; exact hdist.2.2 (hc.2.1.symm.trans ((hnone _ _ h13).trans hc.2.2.2))
        · intro h23; exact hdist.2.1.symm (hc.2.2.1.symm.trans ((hnone _ _ h23).trans hc.2.2.2))
      obtain ⟨i, j, hsame, hne⟩ := hzero
      rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hsame hne, mul_zero]

/-- Exact split of `True` into `OppCut02` and `¬ OppCut02` for `fourEdgeFlatTriplePred`. -/
theorem fourEdgeFlatTriple_split_oppCut02 {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) (v u w : Fin J₀ × Fin J) :
    fourEdgeFlatTriplePred hl hJ p m (fun _ _ _ _ _ => True) L₁ L₂ L₃ L₄ v u w =
      fourEdgeFlatTriplePred hl hJ p m OppCut02 L₁ L₂ L₃ L₄ v u w +
      fourEdgeFlatTriplePred hl hJ p m (fun b₁ b₂ b₃ b₄ T => ¬ OppCut02 b₁ b₂ b₃ b₄ T)
        L₁ L₂ L₃ L₄ v u w := by
  have hlist_add : ∀ {α : Type} (l : List α) (f g : α → ℂ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g; induction l with
    | nil => simp
    | cons a t ih => simp [ih]; ring
  have hterm_add : ∀ (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h) aux₄ aux₃ aux₂ aux₁,
      geodesicWordMeanFlatProbPred p m (fun _ => True)
        (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄) =
      geodesicWordMeanFlatProbPred p m (OppCut02 e₁.b e₂.b e₃.b e₄.b)
        (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄) +
      geodesicWordMeanFlatProbPred p m (fun T => ¬ OppCut02 e₁.b e₂.b e₃.b e₄.b T)
        (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄) := by
    intro e₁ e₂ e₃ e₄ aux₄ aux₃ aux₂ aux₁
    unfold geodesicWordMeanFlatProbPred
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by
      dsimp only
      by_cases h02 : OppCut02 e₁.b e₂.b e₃.b e₄.b T <;> simp [h02]
  unfold fourEdgeFlatTriplePred
  have hl4 : ∀ (f g : FlatEdgeSpec J₀ J h → FlatEdgeSpec J₀ J h → FlatEdgeSpec J₀ J h → FlatEdgeSpec J₀ J h → ℂ),
      (L₁.map fun e₁ => (L₂.map fun e₂ => (L₃.map fun e₃ => (L₄.map fun e₄ => f e₁ e₂ e₃ e₄ + g e₁ e₂ e₃ e₄).sum).sum).sum).sum =
      (L₁.map fun e₁ => (L₂.map fun e₂ => (L₃.map fun e₃ => (L₄.map fun e₄ => f e₁ e₂ e₃ e₄).sum).sum).sum).sum +
      (L₁.map fun e₁ => (L₂.map fun e₂ => (L₃.map fun e₃ => (L₄.map fun e₄ => g e₁ e₂ e₃ e₄).sum).sum).sum).sum := by
    intro f g
    rw [← hlist_add L₁]; refine list_sum_congr_map L₁ fun e₁ _ => ?_
    rw [← hlist_add L₂]; refine list_sum_congr_map L₂ fun e₂ _ => ?_
    rw [← hlist_add L₃]; refine list_sum_congr_map L₃ fun e₃ _ => ?_
    exact hlist_add L₄ (f e₁ e₂ e₃) (g e₁ e₂ e₃)
  rw [← hl4]
  refine list_sum_congr_map L₁ fun e₁ _ => list_sum_congr_map L₂ fun e₂ _ =>
    list_sum_congr_map L₃ fun e₃ _ => list_sum_congr_map L₄ fun e₄ _ => ?_
  simp only [hterm_add, mul_add, Finset.sum_add_distrib]

/-- Exact opposite-cut factorization of `fourEdgeFlatTriplePred ... OppCut02` for arbitrary
realized edge lists `L₁, L₂, L₃, L₄`. -/
theorem fourEdgeFlatTriple_oppCut02_factor {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) (v u w : Fin J₀ × Fin J) (hpv : p v ≠ 0) :
    fourEdgeFlatTriplePred hl hJ p m OppCut02 L₁ L₂ L₃ L₄ v u w =
      (((p v : ℝ) : ℂ))⁻¹ *
        twoEdgeFlatSum hl hJ p m L₄ L₃ v u *
        twoEdgeFlatSum hl hJ p m L₂ L₁ v w := by
  have hfac_pt : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
      geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) =
      (((p v : ℝ) : ℂ))⁻¹ *
      (let L12 := edgeFactorList b₄ v aux₄ ++ edgeFactorList b₃ u aux₃
       have hpos12 : 0 < L12.length := by
         simp only [L12, List.length_append, edgeFactorList_length]; cases b₄ <;> cases b₃ <;> decide
       geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
         match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
      (let L34 := edgeFactorList b₂ v aux₂ ++ edgeFactorList b₁ w aux₁
       have hpos34 : 0 < L34.length := by
         simp only [L34, List.length_append, edgeFactorList_length]; cases b₂ <;> cases b₁ <;> decide
       geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
         match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
    intro b₁ b₂ b₃ b₄ aux₁ aux₂ aux₃ aux₄
    let k₁ := lenB b₄ + lenB b₃ - 1
    let k₂ := lenB b₂ + lenB b₁ - 1
    have hk1 : k₁ + 1 = lenB b₄ + lenB b₃ := by dsimp only [k₁]; cases b₄ <;> cases b₃ <;> rfl
    have hk2 : k₂ + 1 = lenB b₂ + lenB b₁ := by dsimp only [k₂]; cases b₂ <;> cases b₁ <;> rfl
    have htot : (k₁ + 1) + (k₂ + 1) = fourEdgeLen b₁ b₂ b₃ b₄ + 1 := by
      rw [hk1, hk2, fourEdgeLen_succ]; omega
    let xs : Fin ((k₁ + 1) + (k₂ + 1)) → Fin J₀ × Fin J := fun i =>
      fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄ (i.cast htot)
    have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄
    have hxs0 : xs ⟨0, by omega⟩ = v := by
      have : (⟨0, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner0 b₁ b₂ b₃ b₄ := Fin.ext rfl
      dsimp only [xs]; rw [this, hc.1]
    have hxs1 : xs ⟨k₁ + 1, by omega⟩ = v := by
      have : (⟨k₁ + 1, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner2 b₁ b₂ b₃ b₄ := Fin.ext hk1
      dsimp only [xs]; rw [this, hc.2.2.1]
    have hcf := geodesicWordMeanFlatProb_cutZero_factor (k₁ := k₁) (k₂ := k₂) p m xs
      (hxs1.trans hxs0.symm) (by rwa [hxs0])
    rw [hxs0] at hcf
    have hcast_pred : geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ v w v u aux₁ aux₂ aux₃ aux₄) =
        geodesicWordMeanFlatProbPred p m
          (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl
    rw [hcast_pred, hcf]
    have hL1 : geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) =
        (let L12 := edgeFactorList b₄ v aux₄ ++ edgeFactorList b₃ u aux₃
         have hpos12 : 0 < L12.length := by
           simp only [L12, List.length_append, edgeFactorList_length]; cases b₄ <;> cases b₃ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
           match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
    have hL2 : geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) =
        (let L34 := edgeFactorList b₂ v aux₂ ++ edgeFactorList b₁ w aux₁
         have hpos34 : 0 < L34.length := by
           simp only [L34, List.length_append, edgeFactorList_length]; cases b₂ <;> cases b₁ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
           match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
    rw [hL1, hL2]
  have hmul_list_left : ∀ {α : Type} (c : ℂ) (l : List α) (f : α → ℂ),
      (l.map fun x => c * f x).sum = c * (l.map f).sum := by
    intro α c l f; induction l with
    | nil => simp
    | cons a t ih => simp [ih, mul_add]
  have hmul_list_right : ∀ {α : Type} (l : List α) (f : α → ℂ) (c : ℂ),
      (l.map fun x => f x * c).sum = (l.map f).sum * c := by
    intro α l f c; induction l with
    | nil => simp
    | cons a t ih => simp [ih, add_mul]
  let A (e₄ e₃ : FlatEdgeSpec J₀ J h) : ℂ :=
    ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
    ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
      (let L12 := edgeFactorList e₄.b v aux₄ ++ edgeFactorList e₃.b u aux₃
       have hpos12 : 0 < L12.length := by
         simp only [L12, List.length_append, edgeFactorList_length]; cases e₄.b <;> cases e₃.b <;> decide
       geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
         match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))
  let B (e₂ e₁ : FlatEdgeSpec J₀ J h) : ℂ :=
    ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
    ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
      (let L34 := edgeFactorList e₂.b v aux₂ ++ edgeFactorList e₁.b w aux₁
       have hpos34 : 0 < L34.length := by
         simp only [L34, List.length_append, edgeFactorList_length]; cases e₂.b <;> cases e₁.b <;> decide
       geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
         match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))
  have hswap : ∀ (l₁ l₂ : List (FlatEdgeSpec J₀ J h)) (g : FlatEdgeSpec J₀ J h → FlatEdgeSpec J₀ J h → ℂ),
      (l₁.map fun x => (l₂.map fun y => g x y).sum).sum =
      (l₂.map fun y => (l₁.map fun x => g x y).sum).sum := by
    have hadd : ∀ (l : List (FlatEdgeSpec J₀ J h)) (f₁ f₂ : FlatEdgeSpec J₀ J h → ℂ),
        (l.map fun y => f₁ y + f₂ y).sum = (l.map f₁).sum + (l.map f₂).sum := by
      intro l f₁ f₂; induction l with
      | nil => simp
      | cons b s ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    intro l₁ l₂ g; induction l₁ generalizing l₂ with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, hadd]
  have hterm : ∀ e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h,
      (∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ v u aux₄ *
       ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u v aux₃ *
       ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v w aux₂ *
       ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ w v aux₁ *
         geodesicWordMeanFlatProbPred p m (OppCut02 e₁.b e₂.b e₃.b e₄.b)
           (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b v w v u aux₁ aux₂ aux₃ aux₄)) =
      (((p v : ℝ) : ℂ))⁻¹ * A e₄ e₃ * B e₂ e₁ := by
    intro e₁ e₂ e₃ e₄
    simp_rw [hfac_pt]
    dsimp only [A, B]
    have hpull : ∀ (f₄ : EdgeAux e₄.b J₀ J → ℂ) (f₃ : EdgeAux e₃.b J₀ J → ℂ)
        (f₂ : EdgeAux e₂.b J₀ J → ℂ) (f₁ : EdgeAux e₁.b J₀ J → ℂ)
        (g₁₂ : EdgeAux e₄.b J₀ J → EdgeAux e₃.b J₀ J → ℂ)
        (g₃₄ : EdgeAux e₂.b J₀ J → EdgeAux e₁.b J₀ J → ℂ) (c : ℂ),
        (∑ x₄, f₄ x₄ * ∑ x₃, f₃ x₃ * ∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * (c * g₁₂ x₄ x₃ * g₃₄ x₂ x₁)) =
        c * (∑ x₄, f₄ x₄ * ∑ x₃, f₃ x₃ * g₁₂ x₄ x₃) * (∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) := by
      intro f₄ f₃ f₂ f₁ g₁₂ g₃₄ c
      symm
      rw [show c * (∑ x₄, f₄ x₄ * ∑ x₃, f₃ x₃ * g₁₂ x₄ x₃) * (∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) =
          ∑ x₄, c * (f₄ x₄ * ∑ x₃, f₃ x₃ * g₁₂ x₄ x₃) * (∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) by
            rw [← Finset.sum_mul, ← Finset.mul_sum]]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [show c * (f₄ x₄ * ∑ x₃, f₃ x₃ * g₁₂ x₄ x₃) * (∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) =
          f₄ x₄ * ∑ x₃, (f₃ x₃ * g₁₂ x₄ x₃) * (c * ∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) by
            rw [← Finset.sum_mul]; ring]
      congr 1; refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [show (f₃ x₃ * g₁₂ x₄ x₃) * (c * ∑ x₂, f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) =
          f₃ x₃ * ∑ x₂, (f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) * (c * g₁₂ x₄ x₃) by
            rw [← Finset.sum_mul]; ring]
      congr 1; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [show (f₂ x₂ * ∑ x₁, f₁ x₁ * g₃₄ x₂ x₁) * (c * g₁₂ x₄ x₃) =
          f₂ x₂ * ∑ x₁, (f₁ x₁ * g₃₄ x₂ x₁) * (c * g₁₂ x₄ x₃) by
            rw [← Finset.sum_mul]; ring]
      congr 1; refine Finset.sum_congr rfl fun x₁ _ => by ring
    exact hpull _ _ _ _ _ _ _
  unfold fourEdgeFlatTriplePred twoEdgeFlatSum
  simp_rw [hterm]
  have h1 : ∀ e₁ e₂ e₃, (L₄.map fun e₄ => (((p v : ℝ) : ℂ))⁻¹ * A e₄ e₃ * B e₂ e₁).sum =
      (L₄.map fun e₄ => A e₄ e₃).sum * ((((p v : ℝ) : ℂ))⁻¹ * B e₂ e₁) := fun e₁ e₂ e₃ => by
    rw [← hmul_list_right L₄ (fun e₄ => A e₄ e₃) ((((p v : ℝ) : ℂ))⁻¹ * B e₂ e₁)]
    exact list_sum_congr_map L₄ fun e₄ _ => by ring
  simp_rw [h1, hmul_list_right]
  have h1' : (L₃.map fun e₃ => (L₄.map fun e₄ => A e₄ e₃).sum).sum =
      (L₄.map fun e₄ => (L₃.map fun e₃ => A e₄ e₃).sum).sum := hswap L₃ L₄ (fun e₃ e₄ => A e₄ e₃)
  rw [h1']
  have h2 : ∀ e₁, (L₂.map fun e₂ =>
      (L₄.map fun e₄ => (L₃.map fun e₃ => A e₄ e₃).sum).sum * ((((p v : ℝ) : ℂ))⁻¹ * B e₂ e₁)).sum =
      (((p v : ℝ) : ℂ))⁻¹ * (L₄.map fun e₄ => (L₃.map fun e₃ => A e₄ e₃).sum).sum *
        (L₂.map fun e₂ => B e₂ e₁).sum := fun e₁ => by
    rw [← hmul_list_left]; refine list_sum_congr_map L₂ fun e₂ _ => by ring
  simp_rw [h2, hmul_list_left]
  rw [hswap L₁ L₂ (fun e₁ e₂ => B e₂ e₁)]
  rfl

/-- **First Discriminating Test (Exact Cut Identity):**
for distinct `(v, u, w)` (including coincident old labels) and `p v ≠ 0`, subtracting the
disconnected product `p u * p v * p w` isolates `DistinctCorners` plus the explicit two-edge
defect `(p v)⁻¹ * (twoEdge(v, u) * twoEdge(v, w) - (p v * p u) * (p v * p w))`. -/
theorem fourEdgeFlatTriple_sub_prod_eq_distinct {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) {v u w : Fin J₀ × Fin J}
    (hdist : u ≠ v ∧ w ≠ v ∧ u ≠ w) (hpv : p v ≠ 0) :
    fourEdgeFlatTriplePred hl hJ p m (fun _ _ _ _ _ => True) L₁ L₂ L₃ L₄ v u w -
        ((p u * p v * p w : ℝ) : ℂ) =
      fourEdgeFlatTriplePred hl hJ p m DistinctCorners L₁ L₂ L₃ L₄ v u w +
      (((p v : ℝ) : ℂ))⁻¹ *
        (twoEdgeFlatSum hl hJ p m L₄ L₃ v u * twoEdgeFlatSum hl hJ p m L₂ L₁ v w -
          ((p v * p u : ℝ) : ℂ) * ((p v * p w : ℝ) : ℂ)) := by
  have hpvc : ((p v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpv
  rw [fourEdgeFlatTriple_split_oppCut02, fourEdgeFlatTriple_oppCut02_factor hl hJ p m L₁ L₂ L₃ L₄ v u w hpv,
    fourEdgeFlatTriple_notOppCut02_eq_distinct hl hJ p m L₁ L₂ L₃ L₄ hdist]
  push_cast
  field_simp [hpvc]
  ring

/-- Quantitative error bound from `fourEdgeFlatTriple_sub_prod_eq_distinct`. -/
theorem fourEdgeFlatTriple_sub_prod_sub_distinct_norm_le {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ}
    (hJ : 0 < J) {p : Fin J₀ × Fin J → ℝ} (m : List (Fin J₀) → ℂ)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) {v u w : Fin J₀ × Fin J}
    (hdist : u ≠ v ∧ w ≠ v ∧ u ≠ w) (hpv : 0 < p v)
    (hpu_nn : 0 ≤ p u) (hpw_nn : 0 ≤ p w) (hpu_le : p u ≤ 1) (hpw_le : p w ≤ 1)
    {δ₂ : ℝ} (hδ₂_nn : 0 ≤ δ₂)
    (hvu : ‖twoEdgeFlatSum hl hJ p m L₄ L₃ v u - ((p v * p u : ℝ) : ℂ)‖ ≤ δ₂)
    (hvw : ‖twoEdgeFlatSum hl hJ p m L₂ L₁ v w - ((p v * p w : ℝ) : ℂ)‖ ≤ δ₂) :
    ‖(fourEdgeFlatTriplePred hl hJ p m (fun _ _ _ _ _ => True) L₁ L₂ L₃ L₄ v u w -
        ((p u * p v * p w : ℝ) : ℂ)) -
      fourEdgeFlatTriplePred hl hJ p m DistinctCorners L₁ L₂ L₃ L₄ v u w‖ ≤
      2 * δ₂ + (p v)⁻¹ * δ₂ ^ 2 := by
  rw [fourEdgeFlatTriple_sub_prod_eq_distinct hl hJ p m L₁ L₂ L₃ L₄ hdist hpv.ne',
    add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpv.le]
  set a := twoEdgeFlatSum hl hJ p m L₄ L₃ v u
  set b := twoEdgeFlatSum hl hJ p m L₂ L₁ v w
  set c := ((p v * p u : ℝ) : ℂ)
  set d := ((p v * p w : ℝ) : ℂ)
  have hsplit : a * b - c * d = (a - c) * (b - d) + (a - c) * d + c * (b - d) := by ring
  have hc_norm : ‖c‖ ≤ p v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hpv.le hpu_nn)]
    exact mul_le_of_le_one_right hpv.le hpu_le
  have hd_norm : ‖d‖ ≤ p v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hpv.le hpw_nn)]
    exact mul_le_of_le_one_right hpv.le hpw_le
  have htri : ‖a * b - c * d‖ ≤ δ₂ ^ 2 + δ₂ * p v + p v * δ₂ := by
    rw [hsplit]
    have h1 := norm_add_le ((a - c) * (b - d) + (a - c) * d) (c * (b - d))
    have h2 := norm_add_le ((a - c) * (b - d)) ((a - c) * d)
    have h3 : ‖(a - c) * (b - d)‖ ≤ δ₂ ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul hvu hvw (norm_nonneg _) hδ₂_nn
    have h4 : ‖(a - c) * d‖ ≤ δ₂ * p v := by
      rw [norm_mul]; exact mul_le_mul hvu hd_norm (norm_nonneg _) hδ₂_nn
    have h5 : ‖c * (b - d)‖ ≤ p v * δ₂ := by
      rw [norm_mul]; exact mul_le_mul hc_norm hvw (norm_nonneg _) hpv.le
    linarith
  calc (p v)⁻¹ * ‖a * b - c * d‖
      ≤ (p v)⁻¹ * (δ₂ ^ 2 + δ₂ * p v + p v * δ₂) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpv.le)
    _ = 2 * δ₂ + (p v)⁻¹ * δ₂ ^ 2 := by field_simp [hpv.ne']; ring

end KrewerasCut

section CellTraceExpansion

private theorem trace_mul2_eq_p {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).trace = ∑ a : Fin n, ∑ b : Fin n, A a b * B b a := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem trace_mul4_eq_p {n : ℕ} (A B C E : Matrix (Fin n) (Fin n) ℂ) :
    (A * B * C * E).trace =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n, A a e * B e c * C c b * E b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]

/-- Exact 2-edge word trace identity for `detEdgeMat` around `v → u → v`. -/
theorem cellProj_twoEdge_trace_expand {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (b₁ b₂ : Bool) (c₁ c₂ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    {ζ₁ ζ₂ : HeadIdx4 h → ℂ} (hζ₁ : IsHermCyclic h ζ₁) (hζ₂ : IsHermCyclic h ζ₂)
    (v u : Fin J₀ × Fin J) :
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    let M₁ := detEdgeMat hl hJ₀ hJ perm b₁ c₁ ζ₁ Y
    let M₂ := detEdgeMat hl hJ₀ hJ perm b₂ c₂ ζ₂ Y
    (((D : ℝ)⁻¹ : ℂ) * (cellProj hJ₀ hJ perm v * M₁ * (cellProj hJ₀ hJ perm u * M₂)).trace) =
      ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
      ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ *
        wordTrace hJ₀ hJ hJ₀D perm Q₀ (edgeFactorList b₁ v aux₁ ++ edgeFactorList b₂ u aux₂) U₀ := by
  intro Y M₁ M₂
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  have hcell : ∀ (z : Fin J₀ × Fin J) (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
      (cellProj hJ₀ hJ perm z * A) i j = if sl i = z then A i j else 0 := fun z A i j => by
    simp [cellProj, Matrix.diagonal_mul, sl]
  have hfirst : ∀ (b' : Bool) (z' : Fin J₀ × Fin J) (aux : EdgeAux b' J₀ J) (i j : Fin D),
      sl i ≠ z' →
      listWordProd Y ((edgeFactorList b' z' aux).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j = 0 := by
    intro b' z' aux i j hi
    cases b'
    · simp only [edgeFactorList, List.map_singleton, listWordProd, Matrix.mul_one, pushFactorMatrix]
      rw [hcell, if_neg hi]
    · simp only [edgeFactorList, List.map_cons, List.map_nil, listWordProd, Matrix.mul_one, pushFactorMatrix]
      rw [Matrix.mul_assoc, hcell, if_neg hi]
  have hwt_eq : ∀ (L : List (WordFactor J₀ J)),
      (((D : ℝ)⁻¹ : ℂ) * (listWordProd Y (L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm))).trace) =
      wordTrace hJ₀ hJ hJ₀D perm Q₀ L U₀ := fun L => by
    rw [wordTrace_eq_traceWord, traceWord, ← listWordProd_ofFn_eq_wordProd]
    congr 2
    have hL : List.ofFn (fun r : Fin L.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (L.get r)) =
        L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    exact congrArg (listWordProd Y) hL.symm
  have hlhs : (cellProj hJ₀ hJ perm v * M₁ * (cellProj hJ₀ hJ perm u * M₂)).trace =
      ∑ a : Fin D, ∑ b : Fin D,
        (∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
          listWordProd Y ((edgeFactorList b₁ v aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) a b) *
        (∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ *
          listWordProd Y ((edgeFactorList b₂ u aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) b a) := by
    rw [trace_mul2_eq_p]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : sl a = v
    · by_cases hb : sl b = u
      · rw [cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₁ c₁ hζ₁ v a b,
            cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₂ c₂ hζ₂ u b a]
        simp only [sl] at ha hb; rw [hb, ha]
      · have hz₂ : (∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ *
            listWordProd Y ((edgeFactorList b₂ u aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) b a) = 0 :=
          Finset.sum_eq_zero fun aux₂ _ => by rw [hfirst b₂ u aux₂ b a hb, mul_zero]
        rw [hcell u M₂ b a, if_neg hb, mul_zero, hz₂, mul_zero]
    · have hz₁ : (∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
          listWordProd Y ((edgeFactorList b₁ v aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) a b) = 0 :=
        Finset.sum_eq_zero fun aux₁ _ => by rw [hfirst b₁ v aux₁ a b ha, mul_zero]
      rw [hcell v M₁ a b, if_neg ha, zero_mul, hz₁, zero_mul]
  let W₁ (aux₁ : EdgeAux b₁ J₀ J) (i j : Fin D) :=
    listWordProd Y ((edgeFactorList b₁ v aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  let W₂ (aux₂ : EdgeAux b₂ J₀ J) (i j : Fin D) :=
    listWordProd Y ((edgeFactorList b₂ u aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  have hcomm2 :
      (∑ a : Fin D, ∑ b : Fin D, ∑ aux₁ : EdgeAux b₁ J₀ J, ∑ aux₂ : EdgeAux b₂ J₀ J,
        ((D : ℝ)⁻¹ : ℂ) * edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
          edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ * W₁ aux₁ a b * W₂ aux₂ b a) =
      (∑ aux₁ : EdgeAux b₁ J₀ J, ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ a : Fin D, ∑ b : Fin D,
        ((D : ℝ)⁻¹ : ℂ) * edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
          edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ * W₁ aux₁ a b * W₂ aux₂ b a) := by
    have := Finset.sum_comm (s := (Finset.univ : Finset (Fin D × Fin D)))
      (t := (Finset.univ : Finset (EdgeAux b₁ J₀ J × EdgeAux b₂ J₀ J)))
      (f := fun ab xy => ((D : ℝ)⁻¹ : ℂ) * edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u xy.1 *
        edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v xy.2 * W₁ xy.1 ab.1 ab.2 * W₂ xy.2 ab.2 ab.1)
    simpa only [Fintype.sum_prod_type] using this
  rw [hlhs]
  simp_rw [← hwt_eq, List.map_append, listWordProd_append, trace_mul2_eq_p, Finset.mul_sum, Finset.sum_mul]
  trans (∑ a : Fin D, ∑ b : Fin D, ∑ aux₁ : EdgeAux b₁ J₀ J, ∑ aux₂ : EdgeAux b₂ J₀ J,
      ((D : ℝ)⁻¹ : ℂ) * edgeFactorWeight hl hJ b₁ c₁ ζ₁ v u aux₁ *
        edgeFactorWeight hl hJ b₂ c₂ ζ₂ u v aux₂ * W₁ aux₁ a b * W₂ aux₂ b a)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aux₁ _ => Finset.sum_congr rfl fun aux₂ _ => by dsimp only [W₁, W₂]; ring
  · rw [hcomm2]
    refine Finset.sum_congr rfl fun aux₁ _ => Finset.sum_congr rfl fun aux₂ _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp only [W₁, W₂]; ring

/-- Exact 4-edge word trace identity for `detEdgeMat` around `u₀ → u₃ → u₂ → u₁ → u₀`. -/
theorem cellProj_fourEdge_trace_expand {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (b₁ b₂ b₃ b₄ : Bool)
    (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    {ζ₁ ζ₂ ζ₃ ζ₄ : HeadIdx4 h → ℂ}
    (hζ₁ : IsHermCyclic h ζ₁) (hζ₂ : IsHermCyclic h ζ₂)
    (hζ₃ : IsHermCyclic h ζ₃) (hζ₄ : IsHermCyclic h ζ₄)
    (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J) :
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    let M₁ := detEdgeMat hl hJ₀ hJ perm b₁ c₁ ζ₁ Y
    let M₂ := detEdgeMat hl hJ₀ hJ perm b₂ c₂ ζ₂ Y
    let M₃ := detEdgeMat hl hJ₀ hJ perm b₃ c₃ ζ₃ Y
    let M₄ := detEdgeMat hl hJ₀ hJ perm b₄ c₄ ζ₄ Y
    (((D : ℝ)⁻¹ : ℂ) *
      (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
       (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace) =
      ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
      ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
      ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
      ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
        wordTrace hJ₀ hJ hJ₀D perm Q₀
          (List.ofFn fun r => WordFactor.joint
            (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ r)) U₀ := by
  intro Y M₁ M₂ M₃ M₄
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  have hword_list : ∀ aux₁ aux₂ aux₃ aux₄,
      List.ofFn (fun r => WordFactor.joint (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ r)) =
      edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃ ++
      edgeFactorList b₂ u₂ aux₂ ++ edgeFactorList b₁ u₁ aux₁ := fun a₁ a₂ a₃ a₄ => by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      simp [fourEdgeWord, edgeFactorList, fourEdgeLen, lenB, List.ofFn_succ]
  simp_rw [hword_list]
  have hcell : ∀ (z : Fin J₀ × Fin J) (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
      (cellProj hJ₀ hJ perm z * A) i j = if sl i = z then A i j else 0 := fun z A i j => by
    simp [cellProj, Matrix.diagonal_mul, sl]
  have hfirst : ∀ (b' : Bool) (z' : Fin J₀ × Fin J) (aux : EdgeAux b' J₀ J) (i j : Fin D),
      sl i ≠ z' →
      listWordProd Y ((edgeFactorList b' z' aux).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j = 0 := by
    intro b' z' aux i j hi
    cases b'
    · simp only [edgeFactorList, List.map_singleton, listWordProd, Matrix.mul_one, pushFactorMatrix]
      rw [hcell, if_neg hi]
    · simp only [edgeFactorList, List.map_cons, List.map_nil, listWordProd, Matrix.mul_one, pushFactorMatrix]
      rw [Matrix.mul_assoc, hcell, if_neg hi]
  have hwt_eq : ∀ (L : List (WordFactor J₀ J)),
      (((D : ℝ)⁻¹ : ℂ) * (listWordProd Y (L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm))).trace) =
      wordTrace hJ₀ hJ hJ₀D perm Q₀ L U₀ := fun L => by
    rw [wordTrace_eq_traceWord, traceWord, ← listWordProd_ofFn_eq_wordProd]
    congr 2
    have hL : List.ofFn (fun r : Fin L.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (L.get r)) =
        L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    exact congrArg (listWordProd Y) hL.symm
  let W₄ (aux₄ : EdgeAux b₄ J₀ J) (i j : Fin D) : ℂ :=
    listWordProd Y ((edgeFactorList b₄ u₀ aux₄).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  let W₃ (aux₃ : EdgeAux b₃ J₀ J) (i j : Fin D) : ℂ :=
    listWordProd Y ((edgeFactorList b₃ u₃ aux₃).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  let W₂ (aux₂ : EdgeAux b₂ J₀ J) (i j : Fin D) : ℂ :=
    listWordProd Y ((edgeFactorList b₂ u₂ aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  let W₁ (aux₁ : EdgeAux b₁ J₀ J) (i j : Fin D) : ℂ :=
    listWordProd Y ((edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j
  have hlhs : (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
       (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace =
      ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (∑ aux₄, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ * W₄ aux₄ a e) *
        (∑ aux₃, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ * W₃ aux₃ e c) *
        (∑ aux₂, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ * W₂ aux₂ c b) *
        (∑ aux₁, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ * W₁ aux₁ b a) := by
    rw [trace_mul4_eq_p]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases ha : sl a = u₀
    · by_cases hb : sl b = u₁
      · by_cases hc : sl c = u₂
        · by_cases he : sl e = u₃
          · rw [cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₄ c₄ hζ₄ u₀ a e,
                cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₃ c₃ hζ₃ u₃ e c,
                cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₂ c₂ hζ₂ u₂ c b,
                cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b₁ c₁ hζ₁ u₁ b a]
            simp only [sl] at ha hb hc he; rw [he, hc, hb, ha]
          · have hz₃ : (∑ aux₃, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ * W₃ aux₃ e c) = 0 :=
              Finset.sum_eq_zero fun aux₃ _ => by dsimp only [W₃]; rw [hfirst b₃ u₃ aux₃ e c he, mul_zero]
            rw [hcell u₃ M₃ e c, if_neg he, hz₃]; ring
        · have hz₂ : (∑ aux₂, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ * W₂ aux₂ c b) = 0 :=
            Finset.sum_eq_zero fun aux₂ _ => by dsimp only [W₂]; rw [hfirst b₂ u₂ aux₂ c b hc, mul_zero]
          rw [hcell u₂ M₂ c b, if_neg hc, hz₂]; ring
      · have hz₁ : (∑ aux₁, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ * W₁ aux₁ b a) = 0 :=
          Finset.sum_eq_zero fun aux₁ _ => by dsimp only [W₁]; rw [hfirst b₁ u₁ aux₁ b a hb, mul_zero]
        rw [hcell u₁ M₁ b a, if_neg hb, hz₁]; ring
    · have hz₄ : (∑ aux₄, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ * W₄ aux₄ a e) = 0 :=
        Finset.sum_eq_zero fun aux₄ _ => by dsimp only [W₄]; rw [hfirst b₄ u₀ aux₄ a e ha, mul_zero]
      rw [hcell u₀ M₄ a e, if_neg ha, hz₄]; ring
  have hprod_collapse :
      (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
        ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
          (((D : ℝ)⁻¹ : ℂ) *
            edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
            edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
            edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
            edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
            W₄ aux₄ a e * W₃ aux₃ e c * W₂ aux₂ c b * W₁ aux₁ b a)) =
      (∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
       ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (((D : ℝ)⁻¹ : ℂ) *
            edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
            edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
            edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
            edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
            W₄ aux₄ a e * W₃ aux₃ e c * W₂ aux₂ c b * W₁ aux₁ b a)) := by
    have := Finset.sum_comm
      (s := (Finset.univ : Finset ((Fin D × Fin D) × (Fin D × Fin D))))
      (t := (Finset.univ : Finset ((EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J) × (EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J))))
      (f := fun x y => ((D : ℝ)⁻¹ : ℂ) *
        edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ y.1.1 *
        edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ y.1.2 *
        edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ y.2.1 *
        edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ y.2.2 *
        W₄ y.1.1 x.1.1 x.2.2 * W₃ y.1.2 x.2.2 x.2.1 * W₂ y.2.1 x.2.1 x.1.2 * W₁ y.2.2 x.1.2 x.1.1)
    simpa only [Fintype.sum_prod_type] using this
  have hmul4 : ∀ (f₄ : EdgeAux b₄ J₀ J → ℂ) (f₃ : EdgeAux b₃ J₀ J → ℂ)
      (f₂ : EdgeAux b₂ J₀ J → ℂ) (f₁ : EdgeAux b₁ J₀ J → ℂ),
      (∑ aux₄, f₄ aux₄) * (∑ aux₃, f₃ aux₃) * (∑ aux₂, f₂ aux₂) * (∑ aux₁, f₁ aux₁) =
      ∑ aux₄, ∑ aux₃, ∑ aux₂, ∑ aux₁, f₄ aux₄ * f₃ aux₃ * f₂ aux₂ * f₁ aux₁ := by
    intro f₄ f₃ f₂ f₁; symm; simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hlhs]
  simp_rw [← hwt_eq, List.map_append, listWordProd_append, trace_mul4_eq_p, hmul4, Finset.mul_sum]
  trans (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      ∑ aux₄ : EdgeAux b₄ J₀ J, ∑ aux₃ : EdgeAux b₃ J₀ J,
      ∑ aux₂ : EdgeAux b₂ J₀ J, ∑ aux₁ : EdgeAux b₁ J₀ J,
        (((D : ℝ)⁻¹ : ℂ) *
          edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
          edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
          edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
          edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
          W₄ aux₄ a e * W₃ aux₃ e c * W₂ aux₂ c b * W₁ aux₁ b a))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun aux₄ _ => Finset.sum_congr rfl fun aux₃ _ =>
      Finset.sum_congr rfl fun aux₂ _ => Finset.sum_congr rfl fun aux₁ _ => by ring
  · rw [hprod_collapse]
    refine Finset.sum_congr rfl fun aux₄ _ => Finset.sum_congr rfl fun aux₃ _ =>
      Finset.sum_congr rfl fun aux₂ _ => Finset.sum_congr rfl fun aux₁ _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only [W₄, W₃, W₂, W₁]; ring

/-- Exact equivalence between `Joint.mass (rows (asBlocks sl Q) v u)` and `Tr(P_v Q P_u Q)` for
Hermitian `Q`. -/
theorem mass_asBlocks_eq_cellProj_trace {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian)
    (v u : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    ((Joint.mass (Joint.rows (asBlocks sl Q) v u) : ℝ) : ℂ) =
      (cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm u *
        (cellProj hJ₀ hJ perm u * Q * cellProj hJ₀ hJ perm v)).trace := by
  intro sl
  have hcell : ∀ (z₁ z₂ : Fin J₀ × Fin J) (i j : Fin D),
      (cellProj hJ₀ hJ perm z₁ * Q * cellProj hJ₀ hJ perm z₂) i j =
        if sl i = z₁ ∧ sl j = z₂ then Q i j else 0 := fun z₁ z₂ i j => by
    simp only [cellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, sl]
    split_ifs <;> simp_all
  have hQadj : ∀ i j : Fin D, star (Q i j) = Q j i := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M j i) hQ.eq
  rw [Joint.mass_cast, trace_mul2_eq_p]
  simp only [Joint.gram, Joint.rows, asBlocks, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, hcell]
  have hrank : ∀ (z : Fin J₀ × Fin J) (p : FibreOf sl z), sl (rankEquiv sl ⟨z, p⟩) = z :=
    fun z p => p.2
  have heq_f : ∀ (z₁ z₂ : Fin J₀ × Fin J) (f : Fin D → ℂ),
      (∑ i : Fin D, if sl i = z₁ then f i else 0) = ∑ p : FibreOf sl z₁, f (rankEquiv sl ⟨z₁, p⟩) := by
    intro z₁ _ f
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single z₁]
    · refine Finset.sum_congr rfl fun p _ => by rw [hrank, if_pos rfl]
    · intro z _ hz; refine Finset.sum_eq_zero fun p _ => by rw [hrank, if_neg hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  symm
  trans ∑ a : Fin D, if sl a = v then
      ∑ b : Fin D, if sl b = u then Q a b * Q b a else 0 else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : sl a = v
    · rw [if_pos ha]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : sl b = u <;> simp [ha, hb]
    · rw [if_neg ha]; refine Finset.sum_eq_zero fun b _ => by simp [ha]
  · rw [heq_f v u]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [heq_f u v]
    refine Finset.sum_congr rfl fun q _ => by rw [hQadj]

/-- Exact equivalence between `Joint.cross (rows (asBlocks sl Q) v u) (rows (asBlocks sl Q) v w)`
and `(Tr((P_v Q P_u)(P_u Q P_v)(P_v Q P_w)(P_w Q P_v))).re` for Hermitian `Q`. -/
theorem cross_asBlocks_eq_cellProj_trace {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q.IsHermitian)
    (v u w : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    Joint.cross (Joint.rows (asBlocks sl Q) v u) (Joint.rows (asBlocks sl Q) v w) =
      ((cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm u) *
       (cellProj hJ₀ hJ perm u * Q * cellProj hJ₀ hJ perm v) *
       (cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm w) *
       (cellProj hJ₀ hJ perm w * Q * cellProj hJ₀ hJ perm v)).trace.re := by
  intro sl
  have hcell : ∀ (z₁ z₂ : Fin J₀ × Fin J) (i j : Fin D),
      (cellProj hJ₀ hJ perm z₁ * Q * cellProj hJ₀ hJ perm z₂) i j =
        if sl i = z₁ ∧ sl j = z₂ then Q i j else 0 := fun z₁ z₂ i j => by
    simp only [cellProj, Matrix.diagonal_mul, Matrix.mul_diagonal, sl]
    split_ifs <;> simp_all
  have hQadj : ∀ i j : Fin D, star (Q i j) = Q j i := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M j i) hQ.eq
  have hrank : ∀ (z : Fin J₀ × Fin J) (p : FibreOf sl z), sl (rankEquiv sl ⟨z, p⟩) = z :=
    fun z p => p.2
  have heq_f : ∀ (z₁ : Fin J₀ × Fin J) (f : Fin D → ℂ),
      (∑ i : Fin D, if sl i = z₁ then f i else 0) = ∑ p : FibreOf sl z₁, f (rankEquiv sl ⟨z₁, p⟩) := by
    intro z₁ f
    rw [← (rankEquiv sl).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single z₁]
    · refine Finset.sum_congr rfl fun p _ => by rw [hrank, if_pos rfl]
    · intro z _ hz; refine Finset.sum_eq_zero fun p _ => by rw [hrank, if_neg hz]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  unfold Joint.cross
  congr 1
  rw [trace_mul4_eq_p]
  simp only [Joint.gram, Joint.rows, asBlocks, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, hcell]
  symm
  trans ∑ a : Fin D, if sl a = v then
      ∑ b : Fin D, if sl b = w then
        ∑ c : Fin D, if sl c = v then
          ∑ e : Fin D, if sl e = u then Q a e * Q e c * Q c b * Q b a else 0
        else 0
      else 0
    else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : sl a = v
    · rw [if_pos ha]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : sl b = w
      · rw [if_pos hb]; refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : sl c = v
        · rw [if_pos hc]; refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : sl e = u <;> simp [ha, hb, hc, he]
        · rw [if_neg hc]; refine Finset.sum_eq_zero fun e _ => by simp [hc]
      · rw [if_neg hb]; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [hb]
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun e _ => by simp [ha]
  · rw [heq_f v]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [heq_f w]; simp_rw [heq_f v, heq_f u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by
      rw [hQadj, hQadj]; ring

/-- Simplify `cellProj_mul_cellProj` inside cyclic products: `(P_v Q P_u)(P_u Q P_v)` has the
same trace as `(P_v Q)(P_u Q)`. -/
theorem trace_cellProj_mul2_simplify {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (Q : Matrix (Fin D) (Fin D) ℂ) (v u : Fin J₀ × Fin J) :
    ((cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm u) *
     (cellProj hJ₀ hJ perm u * Q * cellProj hJ₀ hJ perm v)).trace =
      (cellProj hJ₀ hJ perm v * Q * (cellProj hJ₀ hJ perm u * Q)).trace := by
  have hidem : ∀ z : Fin J₀ × Fin J, cellProj hJ₀ hJ perm z * cellProj hJ₀ hJ perm z = cellProj hJ₀ hJ perm z := by
    intro z; unfold cellProj; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext p; split_ifs <;> simp
  set Pv := cellProj hJ₀ hJ perm v
  set Pu := cellProj hJ₀ hJ perm u
  have h1 : (Pv * Q * Pu) * (Pu * Q * Pv) = ((Pv * Q * (Pu * Pu) * Q)) * Pv := by
    simp only [Matrix.mul_assoc]
  rw [h1, hidem u, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [hidem v]

/-- Simplify `cellProj_mul_cellProj` inside 4-fold cyclic products. -/
theorem trace_cellProj_mul4_simplify {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (Q : Matrix (Fin D) (Fin D) ℂ) (v u w : Fin J₀ × Fin J) :
    ((cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm u) *
     (cellProj hJ₀ hJ perm u * Q * cellProj hJ₀ hJ perm v) *
     (cellProj hJ₀ hJ perm v * Q * cellProj hJ₀ hJ perm w) *
     (cellProj hJ₀ hJ perm w * Q * cellProj hJ₀ hJ perm v)).trace =
      (cellProj hJ₀ hJ perm v * Q * (cellProj hJ₀ hJ perm u * Q) *
       (cellProj hJ₀ hJ perm v * Q) * (cellProj hJ₀ hJ perm w * Q)).trace := by
  have hidem : ∀ z : Fin J₀ × Fin J, cellProj hJ₀ hJ perm z * cellProj hJ₀ hJ perm z = cellProj hJ₀ hJ perm z := by
    intro z; unfold cellProj; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext p; split_ifs <;> simp
  set Pv := cellProj hJ₀ hJ perm v
  set Pu := cellProj hJ₀ hJ perm u
  set Pw := cellProj hJ₀ hJ perm w
  have h1 : (Pv * Q * Pu) * (Pu * Q * Pv) * (Pv * Q * Pw) * (Pw * Q * Pv) =
      (Pv * Q * (Pu * Pu) * Q * (Pv * Pv) * Q * (Pw * Pw) * Q) * Pv := by
    simp only [Matrix.mul_assoc]
  rw [h1, hidem u, hidem v, hidem w, Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [hidem v]

end CellTraceExpansion

end SixBirdsBH.Replica.Gravitational.WallChart
