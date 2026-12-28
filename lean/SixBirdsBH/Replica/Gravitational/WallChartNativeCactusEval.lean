import SixBirdsBH.Replica.Gravitational.WallChartNativeCactus

/-!
# M4B.3 Native Cactus Evaluation: Connected-`B` Partition, Exact `RootedCactus` Decomposition, and `Q`-Cactus Expansions

Consumes `WallChartNativeCactus.fpfBIsolatedSum_eq_sum_openLeg` and `integral_qHermite_mul_condExpPoly`
to establish:
1. **Connected-`B` component partition on `FpfInvolution k`:** `fpfComp0_eq_iff` characterizes the
   connected component `V` of `0` in the `B`-chord crossing graph by `V`-closure, `V`-connectedness,
   and `B`-isolation of every gap `(gapStart V s, gapEnd V s)`.
2. **Multi-gap contraction of `baWord`:** contracts all `V.card` gap chunks uniformly via
   `fpfBIsolatedSum_eq_sum_openLeg`, reducing the outer block to `connectedBCoeff` /
   `nativeBCumulantDensity`.
3. **Exact `RootedCactus` expansion:** proves
   - `synchronizedTrace_abPoly_eq_sum_cactus` (with `nativeBCumulantDensity hl`),
   - `nativeContinuousWordMean_eq_sum_cactus` (with `nativeQCumulantDensity hl`),
   - `nativeCoarseMoment_eq_sum_cactus` (with `nativeQCumulantDensity hl` on coarse cell indicators).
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

private abbrev genB2E : SynchronizedAlgebra 2 := FreeAlgebra.ι ℝ (1 : Fin 2)

/-- Cyclic predecessor in `Fin k` (inverse of `finCycNext`). -/
def finCycPrev {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if i.val = 0 then k - 1 else i.val - 1, by
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
    split_ifs <;> omega⟩

theorem finCycNext_finCycPrev {k : ℕ} (i : Fin k) : finCycNext (finCycPrev i) = i := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  apply Fin.ext
  unfold finCycNext finCycPrev
  dsimp only
  split_ifs with h0
  · rw [show k - 1 + 1 = k by omega, Nat.mod_self]; omega
  · have hlt : i.val - 1 + 1 < k := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]; omega

theorem finCycPrev_finCycNext {k : ℕ} (i : Fin k) : finCycPrev (finCycNext i) = i := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  apply Fin.ext
  unfold finCycNext finCycPrev
  dsimp only
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)]; omega
  · have heq : i.val + 1 = k := by have := i.isLt; omega
    rw [heq, Nat.mod_self, if_pos rfl]; omega

/-- Cyclic shift equivalence on `Fin k` (`i ↦ finCycNext i`). -/
def finCycEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun := finCycNext
  invFun := finCycPrev
  left_inv := finCycPrev_finCycNext
  right_inv := finCycNext_finCycPrev

theorem gapRightIdx_finCycPrev {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (s : Fin V.card) :
    gapRightIdx (Nat.succ_pos k) V (finCycPrev s) = outerIdx V s := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  unfold gapRightIdx finCycPrev
  dsimp only
  split_ifs with hs0 hs1 hs2
  · exfalso; omega
  · -- `s.val = 0`, so `outerIdx V 0 = 0`!
    have hs_eq : s = ⟨0, hr⟩ := Fin.ext hs0
    subst hs_eq
    -- `outerIdx V 0` is the minimum element of `V`, which is `0` since `0 ∈ V`!
    have hmem : outerIdx V ⟨0, hr⟩ ∈ V := by
      unfold outerIdx outerSorted
      exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    have h0_mem : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ outerSorted V :=
      (Finset.mem_sort (· ≤ ·)).mpr h0
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h0_mem
    have hle : outerIdx V ⟨0, hr⟩ ≤ (outerSorted V).get idx := by
      by_cases hidx0 : idx.val = 0
      · have : idx = ⟨0, by rw [outerSorted_length]; exact hr⟩ := Fin.ext hidx0
        subst this; exact le_rfl
      · exact (outerSorted_strictMono V (Fin.mk_lt_mk.mpr (by omega))).le
    rw [hidx] at hle
    exact (Fin.ext (Nat.eq_zero_of_le_zero hle)).symm
  · congr 1; apply Fin.ext; dsimp only; omega
  · exfalso; have := s.isLt; omega

/-! ### Section 1: Connected-`B` components on `FpfInvolution k` -/

section FpfGraph

/-- Two indices `a, b : Fin k` are adjacent in the chord-crossing graph of `g : FpfInvolution k`
if they form a chord (`b = g a`) or their chords cross. -/
def fpfChordsCross {k : ℕ} (g : FpfInvolution k) (a b : Fin k) : Prop :=
  let a1 := min a (g.val a)
  let a2 := max a (g.val a)
  let b1 := min b (g.val b)
  let b2 := max b (g.val b)
  (a1 < b1 ∧ b1 < a2 ∧ a2 < b2) ∨ (b1 < a1 ∧ a1 < b2 ∧ b2 < a2)

def fpfAdj {k : ℕ} (g : FpfInvolution k) (a b : Fin k) : Prop :=
  b = g.val a ∨ fpfChordsCross g a b

theorem fpfAdj_symm {k : ℕ} (g : FpfInvolution k) {a b : Fin k} (h : fpfAdj g a b) :
    fpfAdj g b a := by
  rcases h with rfl | hcr
  · left; exact (g.property.1 a).symm
  · right; exact hcr.symm

def fpfReach {k : ℕ} (g : FpfInvolution k) (a b : Fin k) : Prop :=
  Relation.ReflTransGen (fpfAdj g) a b

theorem fpfReach_symm {k : ℕ} (g : FpfInvolution k) {a b : Fin k} (h : fpfReach g a b) :
    fpfReach g b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (fpfAdj_symm g hstep) ih

/-- Connectedness of the chord-crossing graph of `g : FpfInvolution k` (requires `k > 0`). -/
def fpfConnected {k : ℕ} (g : FpfInvolution k) : Prop :=
  0 < k ∧ ∀ a b : Fin k, fpfReach g a b

/-- Connected component of `0 : Fin (k + 1)` in `g : FpfInvolution (k + 1)`. -/
def fpfComp0 {k : ℕ} (g : FpfInvolution (k + 1)) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun a => fpfReach g ⟨0, Nat.succ_pos k⟩ a

theorem zero_mem_fpfComp0 {k : ℕ} (g : FpfInvolution (k + 1)) :
    (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ fpfComp0 g := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

private theorem fpfRestrictSet_exists {n : ℕ} (V : Finset (Fin n)) (g : FpfInvolution n)
    (hV : ∀ i ∈ V, g.val i ∈ V) (s : Fin V.card) :
    ∃ t : Fin V.card, outerIdx V t = g.val (outerIdx V s) := by
  have hm : g.val (outerIdx V s) ∈ outerSorted V :=
    (Finset.mem_sort (· ≤ ·)).mpr (hV _ ((Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)))
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hm
  exact ⟨idx.cast (outerSorted_length V), by simpa [outerIdx] using hidx⟩

/-- Restricting a `V`-preserving involution `g : FpfInvolution n` to `V.card` via `outerIdx V`. -/
def fpfRestrictSet {n : ℕ} (V : Finset (Fin n)) (g : FpfInvolution n)
    (hV : ∀ i ∈ V, g.val i ∈ V) : FpfInvolution V.card :=
  ⟨fun s => (fpfRestrictSet_exists V g hV s).choose,
   ⟨fun s => (outerIdx_strictMono V).injective (by
      rw [(fpfRestrictSet_exists V g hV _).choose_spec,
        (fpfRestrictSet_exists V g hV s).choose_spec, g.property.1]),
    fun s h => g.property.2 (outerIdx V s) (by
      have h1 := congrArg (outerIdx V) h
      rwa [(fpfRestrictSet_exists V g hV s).choose_spec] at h1)⟩⟩

/-- Clean `outerIdx` transport for `fpfRestrictSet`. -/
theorem outerIdx_fpfRestrictSet {n : ℕ} (V : Finset (Fin n)) (g : FpfInvolution n)
    (hV : ∀ i ∈ V, g.val i ∈ V) (s : Fin V.card) :
    outerIdx V ((fpfRestrictSet V g hV).val s) = g.val (outerIdx V s) :=
  (fpfRestrictSet_exists V g hV s).choose_spec

/-- Gap-isolation predicate on `FpfInvolution (k + 1)` relative to `V ⊆ Fin (k + 1)`:
every index strictly inside gap `s` pairs strictly inside gap `s`. -/
def fpfGapsIsolated {k : ℕ} (V : Finset (Fin (k + 1))) (g : FpfInvolution (k + 1)) : Prop :=
  ∀ (s : Fin V.card) (j : Fin (k + 1)),
    gapStart V s < j.val → j.val < gapEnd V s →
    gapStart V s < (g.val j).val ∧ (g.val j).val < gapEnd V s

/-- Helper: every `j ∉ V` lies in a unique gap `s : Fin V.card` when `0 ∈ V`. -/
theorem exists_gap_of_not_mem {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) {j : Fin (k + 1)} (hj : j ∉ V) :
    ∃ s : Fin V.card, gapStart V s < j.val ∧ j.val < gapEnd V s := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let S : Finset (Fin V.card) := Finset.univ.filter fun s => (outerIdx V s).val < j.val
  have hS : S.Nonempty := by
    refine ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0idx : outerIdx V ⟨0, hr⟩ = ⟨0, Nat.succ_pos k⟩ := by
      have h1 := gapRightIdx_finCycPrev V h0 ⟨0, hr⟩
      -- Simpler: use `outerIdx V 0 ≤ 0` directly
      have h0m : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ outerSorted V := (Finset.mem_sort (· ≤ ·)).mpr h0
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h0m
      have hle : outerIdx V ⟨0, hr⟩ ≤ (outerSorted V).get idx := by
        by_cases hz : idx.val = 0
        · have : idx = ⟨0, by rw [outerSorted_length]; exact hr⟩ := Fin.ext hz; subst this; exact le_rfl
        · exact (outerSorted_strictMono V (Fin.mk_lt_mk.mpr (show 0 < idx.val by omega))).le
      rw [hidx] at hle; exact Fin.ext (Nat.eq_zero_of_le_zero hle)
    rw [h0idx]
    have hjne : j ≠ ⟨0, Nat.succ_pos k⟩ := fun h => hj (h ▸ h0)
    have : j.val ≠ 0 := fun h => hjne (Fin.ext h)
    exact Nat.pos_of_ne_zero this
  let s := S.max' hS
  have hs_mem : s ∈ S := Finset.max'_mem S hS
  have hstart : gapStart V s < j.val := (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, hstart, ?_⟩
  unfold gapEnd
  split_ifs with hs1
  · have hnot : (⟨s.val + 1, hs1⟩ : Fin V.card) ∉ S := fun h => by
      have hle := Finset.le_max' S _ h
      have : s.val + 1 ≤ s.val := hle
      omega
    have hge : j.val ≤ (outerIdx V ⟨s.val + 1, hs1⟩).val := by
      by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩)
    have hne : j ≠ outerIdx V ⟨s.val + 1, hs1⟩ := fun h =>
      hj (h ▸ (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _))
    have : j.val ≠ (outerIdx V ⟨s.val + 1, hs1⟩).val := fun h => hne (Fin.ext h)
    omega
  · exact j.isLt

/-- **Exact characterization of `fpfComp0 g = V`:**
for any `V ⊆ Fin (k + 1)` with `0 ∈ V`, `fpfComp0 g = V` iff `V` is closed under `g`,
the restricted involution `fpfRestrictSet V g hV` is connected, and every gap of `V` is isolated! -/
theorem fpfComp0_eq_iff {k : ℕ} (g : FpfInvolution (k + 1)) (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) :
    fpfComp0 g = V ↔
      ∃ hV : ∀ i ∈ V, g.val i ∈ V,
        fpfConnected (fpfRestrictSet V g hV) ∧ fpfGapsIsolated V g := by
  classical
  have hmem_outer : ∀ i ∈ V, ∃ s : Fin V.card, outerIdx V s = i := fun i hi => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hi)
    exact ⟨idx.cast (outerSorted_length V), by simpa [outerIdx] using hidx⟩
  have houter_mem : ∀ s : Fin V.card, outerIdx V s ∈ V := fun s =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  constructor
  · intro hcomp
    have hV : ∀ i ∈ V, g.val i ∈ V := by
      intro i hi
      rw [← hcomp] at hi ⊢
      have hr : fpfReach g ⟨0, Nat.succ_pos k⟩ i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hr (Or.inl rfl)⟩
    refine ⟨hV, ?_, ?_⟩
    · -- Connectedness of `fpfRestrictSet V g hV`
      refine ⟨Finset.card_pos.mpr ⟨_, h0⟩, fun a b => ?_⟩
      have hreach_full : fpfReach g (outerIdx V a) (outerIdx V b) := by
        have hma : outerIdx V a ∈ fpfComp0 g := hcomp.symm ▸ houter_mem a
        have hmb : outerIdx V b ∈ fpfComp0 g := hcomp.symm ▸ houter_mem b
        have ha : fpfReach g ⟨0, Nat.succ_pos k⟩ (outerIdx V a) := (Finset.mem_filter.mp hma).2
        have hb : fpfReach g ⟨0, Nat.succ_pos k⟩ (outerIdx V b) := (Finset.mem_filter.mp hmb).2
        exact Relation.ReflTransGen.trans (fpfReach_symm g ha) hb
      -- Every vertex along any path starting in `V` stays in `V`, and `outerIdx V` reflects `fpfAdj`!
      have hlifts : ∀ x y : Fin (k + 1), fpfReach g x y →
          ∀ (sx : Fin V.card), outerIdx V sx = x →
          ∃ sy : Fin V.card, outerIdx V sy = y ∧ fpfReach (fpfRestrictSet V g hV) sx sy := by
        intro x y hxy
        induction hxy with
        | refl => intro sx hsx; exact ⟨sx, hsx, Relation.ReflTransGen.refl⟩
        | @tail y z hxy hstep ih =>
          intro sx hsx
          obtain ⟨sy, hsy, hr_xy⟩ := ih sx hsx
          have hzV : z ∈ V := by
            rw [← hcomp]
            have h0y : fpfReach g ⟨0, Nat.succ_pos k⟩ y :=
              (Finset.mem_filter.mp (hcomp.symm ▸ (hsy ▸ houter_mem sy))).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail h0y hstep⟩
          obtain ⟨sz, hsz⟩ := hmem_outer z hzV
          refine ⟨sz, hsz, Relation.ReflTransGen.tail hr_xy ?_⟩
          rcases hstep with rfl | hcr
          · left
            apply (outerIdx_strictMono V).injective
            rw [hsz, outerIdx_fpfRestrictSet, hsy]
          · right
            have hord : ∀ u v : Fin V.card, outerIdx V u < outerIdx V v ↔ u < v :=
              fun u v => (outerIdx_strictMono V).lt_iff_lt
            have hmin : ∀ u : Fin V.card,
                outerIdx V (min u ((fpfRestrictSet V g hV).val u)) = min (outerIdx V u) (g.val (outerIdx V u)) := fun u => by
              rw [← outerIdx_fpfRestrictSet V g hV u]
              exact (outerIdx_strictMono V).monotone.map_min
            have hmax : ∀ u : Fin V.card,
                outerIdx V (max u ((fpfRestrictSet V g hV).val u)) = max (outerIdx V u) (g.val (outerIdx V u)) := fun u => by
              rw [← outerIdx_fpfRestrictSet V g hV u]
              exact (outerIdx_strictMono V).monotone.map_max
            unfold fpfChordsCross at hcr ⊢
            rw [← hsy, ← hsz] at hcr
            simp only [← hord, hmin, hmax]
            exact hcr
      obtain ⟨sb, hsb, hrb⟩ := hlifts (outerIdx V a) (outerIdx V b) hreach_full a rfl
      have : sb = b := (outerIdx_strictMono V).injective hsb
      exact this ▸ hrb
    · -- Gap isolation: if `j` lies in gap `s` and `g j` leaves gap `s`, a chord of `V` crosses `{j, g j}`!
      intro s j hj1 hj2
      by_contra hnot
      have hj_notV : j ∉ V := by
        intro hjV
        obtain ⟨t, ht⟩ := hmem_outer j hjV
        have hlt1 : s < t := (outerIdx_strictMono V).lt_iff_lt.mp (by rw [ht]; exact hj1)
        unfold gapEnd at hj2
        split_ifs at hj2 with hs1
        · have hle : (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ t := Nat.succ_le_of_lt hlt1
          have h2 : outerIdx V ⟨s.val + 1, hs1⟩ ≤ j := ht ▸ (outerIdx_strictMono V).monotone hle
          have : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ j.val := h2
          omega
        · have : t.val < V.card := t.isLt; have : s.val < t.val := hlt1; omega
      have hgj_notV : g.val j ∉ V := fun hgjV =>
        hj_notV (by rw [← g.property.1 j]; exact hV _ hgjV)
      -- Let `a = min j (g j)`, `b = max j (g j)`; since `g j ∉ (gapStart V s, gapEnd V s)` and `g j ∉ V`,
      -- either `g j < gapStart V s` (so `a = g j < gapStart V s < j = b` with `0 < a` since `0 ∈ V`)
      -- or `gapEnd V s < g j` (so `a = j < gapEnd V s < g j = b`, with `gapEnd V s ∈ V` and `0 < a`)!
      let a := min j (g.val j)
      let b := max j (g.val j)
      have ha_lt_b : a < b := lt_of_le_of_ne (min_le_max) (fun h => by
        rcases le_total j (g.val j) with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle] at h; exact g.property.2 j h.symm
        · simp [a, b, min_eq_right hle, max_eq_left hle] at h; exact g.property.2 j h)
      have ha_notV : a ∉ V := by
        rcases le_total j (g.val j) with hle | hle
        · simpa [a, min_eq_left hle] using hj_notV
        · simpa [a, min_eq_right hle] using hgj_notV
      have hb_notV : b ∉ V := by
        rcases le_total j (g.val j) with hle | hle
        · simpa [b, max_eq_right hle] using hgj_notV
        · simpa [b, max_eq_left hle] using hj_notV
      -- Find `vIn ∈ V` with `a < vIn < b`, and note `0 ∈ V` satisfies `0 < a`!
      have h0_lt_a : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) < a := by
        have hne : a ≠ ⟨0, Nat.succ_pos k⟩ := fun h => ha_notV (h ▸ h0)
        exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
      have hvIn : ∃ vIn ∈ V, a < vIn ∧ vIn < b := by
        by_cases hgj_le : (g.val j).val ≤ gapStart V s
        · have hne : g.val j ≠ outerIdx V s := fun h => hgj_notV (h ▸ houter_mem s)
          have hlt : (g.val j).val < gapStart V s := lt_of_le_of_ne hgj_le (fun h => hne (Fin.ext h))
          have hgj_lt_j : g.val j < j := Fin.mk_lt_mk.mpr (lt_trans hlt hj1)
          refine ⟨outerIdx V s, houter_mem s, ?_, ?_⟩
          · simp only [a, min_eq_right hgj_lt_j.le]; exact hlt
          · simp only [b, max_eq_left hgj_lt_j.le]; exact hj1
        · have hgj_ge : gapEnd V s ≤ (g.val j).val := by omega
          unfold gapEnd at hgj_ge hj2
          split_ifs at hgj_ge hj2 with hs1
          · have hne : g.val j ≠ outerIdx V ⟨s.val + 1, hs1⟩ := fun h => hgj_notV (h ▸ houter_mem _)
            have hgt : (outerIdx V ⟨s.val + 1, hs1⟩).val < (g.val j).val :=
              lt_of_le_of_ne hgj_ge (fun h => hne (Fin.ext h.symm))
            have hj_lt_gj : j < g.val j := Fin.mk_lt_mk.mpr (lt_trans hj2 hgt)
            refine ⟨outerIdx V ⟨s.val + 1, hs1⟩, houter_mem _, ?_, ?_⟩
            · simp only [a, min_eq_left hj_lt_gj.le]; exact hj2
            · simp only [b, max_eq_right hj_lt_gj.le]; exact hgt
          · exfalso; have := (g.val j).isLt; omega
      obtain ⟨vIn, hvIn_mem, ha_vIn, hvIn_b⟩ := hvIn
      -- Since `0 ∈ V` and `vIn ∈ V`, `fpfReach g 0 vIn`! Along the path from `0` (outside `(a, b)`)
      -- to `vIn` (inside `(a, b)`), there must be an edge `x → y` crossing from outside `(a, b)` into `(a, b)`!
      have hreach0 : fpfReach g ⟨0, Nat.succ_pos k⟩ vIn :=
        (Finset.mem_filter.mp (hcomp.symm ▸ hvIn_mem)).2
      -- Prove by induction on `hreach0`: if `∀ v ∈ V, ¬ fpfChordsCross g j v`, then `(a < v ∧ v < b)` is
      -- invariant along `fpfAdj g` within `V`!
      have hno_cross : ∀ v ∈ V, ¬ fpfChordsCross g j v := fun v hv hcr => by
        have h0v : fpfReach g ⟨0, Nat.succ_pos k⟩ v := (Finset.mem_filter.mp (hcomp.symm ▸ hv)).2
        have h0j : fpfReach g ⟨0, Nat.succ_pos k⟩ j := Relation.ReflTransGen.tail h0v (Or.inr hcr.symm)
        exact hj_notV (hcomp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0j⟩)
      have hpres_out : ∀ x y : Fin (k + 1), fpfReach g x y →
          x ∈ V → ¬ (a < x ∧ x < b) → ¬ (a < y ∧ y < b) := by
        intro x y hxy
        induction hxy with
        | refl => intro _ hx; exact hx
        | @tail y z hxy hstep ih =>
          intro hxV hxout
          have hyV : y ∈ V := by
            rw [← hcomp] at hxV ⊢
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans (Finset.mem_filter.mp hxV).2 hxy⟩
          have hyout := ih hxV hxout
          have hzV : z ∈ V := by
            rw [← hcomp] at hyV ⊢
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hyV).2 hstep⟩
          -- First: `y` and `g y` lie on the SAME side of `(a, b)` (since `{y, g y}` does not cross `{j, g j}`)!
          have hsame_chord : ∀ u ∈ V, (a < u ∧ u < b) ↔ (a < g.val u ∧ g.val u < b) := by
            intro u hu
            have hnc := hno_cross u hu
            have hu_ne_a : u ≠ a := fun h => ha_notV (h ▸ hu)
            have hu_ne_b : u ≠ b := fun h => hb_notV (h ▸ hu)
            have hgu_ne_a : g.val u ≠ a := fun h => ha_notV (h ▸ hV u hu)
            have hgu_ne_b : g.val u ≠ b := fun h => hb_notV (h ▸ hV u hu)
            have hnc1 : ¬ (a < min u (g.val u) ∧ min u (g.val u) < b ∧ b < max u (g.val u)) :=
              fun h => hnc (Or.inl h)
            have hnc2 : ¬ (min u (g.val u) < a ∧ a < max u (g.val u) ∧ max u (g.val u) < b) :=
              fun h => hnc (Or.inr h)
            constructor <;> intro ⟨h1, h2⟩
            · by_contra hnot_gu
              rcases lt_or_gt_of_ne hgu_ne_a with hlt | hgt
              · have hgu_lt_u : g.val u < u := lt_trans hlt h1
                exact hnc2 ⟨by rw [min_eq_right hgu_lt_u.le]; exact hlt,
                  by rw [max_eq_left hgu_lt_u.le]; exact h1,
                  by rw [max_eq_left hgu_lt_u.le]; exact h2⟩
              · have hgtb : b < g.val u := lt_of_le_of_ne (not_lt.mp fun hltb => hnot_gu ⟨hgt, hltb⟩) hgu_ne_b.symm
                have hu_lt_gu : u < g.val u := lt_trans h2 hgtb
                exact hnc1 ⟨by rw [min_eq_left hu_lt_gu.le]; exact h1,
                  by rw [min_eq_left hu_lt_gu.le]; exact h2,
                  by rw [max_eq_right hu_lt_gu.le]; exact hgtb⟩
            · by_contra hnot_u
              rcases lt_or_gt_of_ne hu_ne_a with hlt | hgt
              · have hu_lt_gu : u < g.val u := lt_trans hlt h1
                exact hnc2 ⟨by rw [min_eq_left hu_lt_gu.le]; exact hlt,
                  by rw [max_eq_right hu_lt_gu.le]; exact h1,
                  by rw [max_eq_right hu_lt_gu.le]; exact h2⟩
              · have hgtb : b < u := lt_of_le_of_ne (not_lt.mp fun hltb => hnot_u ⟨hgt, hltb⟩) hu_ne_b.symm
                have hgu_lt_u : g.val u < u := lt_trans h2 hgtb
                exact hnc1 ⟨by rw [min_eq_right hgu_lt_u.le]; exact h1,
                  by rw [min_eq_right hgu_lt_u.le]; exact h2,
                  by rw [max_eq_left hgu_lt_u.le]; exact hgtb⟩
          -- Hence if `y` is outside `(a, b)`, both endpoints of `{y, g y}` are outside `(a, b)`,
          -- and if `z` were inside `(a, b)`, both endpoints of `{z, g z}` are inside `(a, b)` — so they CANNOT cross!
          intro hzin
          rcases hstep with rfl | hcr
          · exact hyout ((hsame_chord y hyV).mpr hzin)
          · have hgy_out : ¬ (a < g.val y ∧ g.val y < b) := mt (hsame_chord y hyV).mpr hyout
            have hgz_in : a < g.val z ∧ g.val z < b := (hsame_chord z hzV).mp hzin
            have hy1_out : min y (g.val y) < a ∨ b < min y (g.val y) := by
              rcases le_total y (g.val y) with hle | hle
              · rw [min_eq_left hle]
                have hne1 : y ≠ a := fun h => ha_notV (h ▸ hyV)
                have hne2 : y ≠ b := fun h => hb_notV (h ▸ hyV)
                rcases lt_or_gt_of_ne hne1 with h | h
                · exact Or.inl h
                · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt => hyout ⟨h, hlt⟩) hne2.symm)
              · rw [min_eq_right hle]
                have hne1 : g.val y ≠ a := fun h => ha_notV (h ▸ hV y hyV)
                have hne2 : g.val y ≠ b := fun h => hb_notV (h ▸ hV y hyV)
                rcases lt_or_gt_of_ne hne1 with h | h
                · exact Or.inl h
                · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt => hgy_out ⟨h, hlt⟩) hne2.symm)
            have hy2_out : max y (g.val y) < a ∨ b < max y (g.val y) := by
              rcases le_total y (g.val y) with hle | hle
              · rw [max_eq_right hle]
                have hne1 : g.val y ≠ a := fun h => ha_notV (h ▸ hV y hyV)
                have hne2 : g.val y ≠ b := fun h => hb_notV (h ▸ hV y hyV)
                rcases lt_or_gt_of_ne hne1 with h | h
                · exact Or.inl h
                · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt => hgy_out ⟨h, hlt⟩) hne2.symm)
              · rw [max_eq_left hle]
                have hne1 : y ≠ a := fun h => ha_notV (h ▸ hyV)
                have hne2 : y ≠ b := fun h => hb_notV (h ▸ hyV)
                rcases lt_or_gt_of_ne hne1 with h | h
                · exact Or.inl h
                · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt => hyout ⟨h, hlt⟩) hne2.symm)
            have hz1_in : a < min z (g.val z) ∧ min z (g.val z) < b :=
              ⟨lt_min hzin.1 hgz_in.1, (min_le_left _ _).trans_lt hzin.2⟩
            have hz2_in : a < max z (g.val z) ∧ max z (g.val z) < b :=
              ⟨hzin.1.trans_le (le_max_left _ _), max_lt hzin.2 hgz_in.2⟩
            rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rcases hy2_out with hlt | hgt
              · exact absurd (lt_trans hz1_in.1 (lt_trans h2 hlt)) (lt_irrefl _)
              · exact absurd (lt_trans hgt (lt_trans h3 hz2_in.2)) (lt_irrefl _)
            · rcases hy1_out with hlt | hgt
              · exact absurd (lt_trans hz1_in.1 (lt_trans h1 hlt)) (lt_irrefl _)
              · exact absurd (lt_trans hgt (lt_trans h2 hz2_in.2)) (lt_irrefl _)
      exact hpres_out ⟨0, Nat.succ_pos k⟩ vIn hreach0 h0 (fun ⟨h1, _⟩ => absurd (lt_trans h0_lt_a h1) (lt_irrefl _))
        ⟨ha_vIn, hvIn_b⟩
  · -- Converse: if `V` is closed, `fpfRestrictSet V g hV` is connected, and gaps are isolated, then `fpfComp0 g = V`!
    rintro ⟨hV, hconn, hiso⟩
    ext x
    simp only [fpfComp0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · -- `fpfReach g 0 x → x ∈ V`: show `V` is closed under `fpfAdj g`!
      intro hreach
      have hclosed_adj : ∀ u v : Fin (k + 1), u ∈ V → fpfAdj g u v → v ∈ V := by
        intro u v hu hadj
        rcases hadj with rfl | hcr
        · exact hV u hu
        · by_contra hv_notV
          obtain ⟨s, hv1, hv2⟩ := exists_gap_of_not_mem V h0 hv_notV
          obtain ⟨hgv1, hgv2⟩ := hiso s v hv1 hv2
          -- Both `v` and `g v` lie strictly inside `(gapStart V s, gapEnd V s)`, while NO element of `V` does!
          have hno_V_in_gap : ∀ w ∈ V, w.val ≤ gapStart V s ∨ gapEnd V s ≤ w.val := by
            intro w hw
            obtain ⟨t, rfl⟩ := hmem_outer w hw
            by_cases hts : t ≤ s
            · left; exact (outerIdx_strictMono V).monotone hts
            · right
              have hlt : s < t := lt_of_not_ge hts
              unfold gapEnd
              split_ifs with hs1
              · exact (outerIdx_strictMono V).monotone (Nat.succ_le_of_lt hlt)
              · exfalso; have := t.isLt; have : s.val < t.val := hlt; omega
          have hu_out := hno_V_in_gap u hu
          have hgu_out := hno_V_in_gap (g.val u) (hV u hu)
          -- Therefore `min v (g v), max v (g v) ∈ (gapStart V s, gapEnd V s)` while `min u (g u), max u (g u) ∉ (gapStart V s, gapEnd V s)`!
          have hv1_in : gapStart V s < (min v (g.val v)).val ∧ (min v (g.val v)).val < gapEnd V s := by
            rcases le_total v (g.val v) with hle | hle
            · rw [min_eq_left hle]; exact ⟨hv1, hv2⟩
            · rw [min_eq_right hle]; exact ⟨hgv1, hgv2⟩
          have hv2_in : gapStart V s < (max v (g.val v)).val ∧ (max v (g.val v)).val < gapEnd V s := by
            rcases le_total v (g.val v) with hle | hle
            · rw [max_eq_right hle]; exact ⟨hgv1, hgv2⟩
            · rw [max_eq_left hle]; exact ⟨hv1, hv2⟩
          have hu1_out : (min u (g.val u)).val ≤ gapStart V s ∨ gapEnd V s ≤ (min u (g.val u)).val := by
            rcases le_total u (g.val u) with hle | hle
            · rwa [min_eq_left hle]
            · rwa [min_eq_right hle]
          have hu2_out : (max u (g.val u)).val ≤ gapStart V s ∨ gapEnd V s ≤ (max u (g.val u)).val := by
            rcases le_total u (g.val u) with hle | hle
            · rwa [max_eq_right hle]
            · rwa [max_eq_left hle]
          rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · have h1v : (min u (g.val u)).val < (min v (g.val v)).val := h1
            have h2v : (min v (g.val v)).val < (max u (g.val u)).val := h2
            have h3v : (max u (g.val u)).val < (max v (g.val v)).val := h3
            omega
          · have h1v : (min v (g.val v)).val < (min u (g.val u)).val := h1
            have h2v : (min u (g.val u)).val < (max v (g.val v)).val := h2
            have h3v : (max v (g.val v)).val < (max u (g.val u)).val := h3
            omega
      induction hreach with
      | refl => exact h0
      | tail _ hstep ih => exact hclosed_adj _ _ ih hstep
    · -- `x ∈ V → fpfReach g 0 x`: transport connectedness of `fpfRestrictSet V g hV` along `outerIdx V`!
      intro hxV
      obtain ⟨s0, hs0⟩ := hmem_outer ⟨0, Nat.succ_pos k⟩ h0
      obtain ⟨sx, hsx⟩ := hmem_outer x hxV
      have hreachV := hconn.2 s0 sx
      rw [← hs0, ← hsx]
      clear hs0 hsx hxV x
      induction hreachV with
      | refl => exact Relation.ReflTransGen.refl
      | @tail sy sz _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hstep with rfl | hcr
        · left; exact outerIdx_fpfRestrictSet V g hV sy
        · right
          have hord : ∀ u v : Fin V.card, outerIdx V u < outerIdx V v ↔ u < v :=
            fun u v => (outerIdx_strictMono V).lt_iff_lt
          have hmin : ∀ u : Fin V.card,
              outerIdx V (min u ((fpfRestrictSet V g hV).val u)) = min (outerIdx V u) (g.val (outerIdx V u)) := fun u => by
            rw [← outerIdx_fpfRestrictSet V g hV u]
            exact (outerIdx_strictMono V).monotone.map_min
          have hmax : ∀ u : Fin V.card,
              outerIdx V (max u ((fpfRestrictSet V g hV).val u)) = max (outerIdx V u) (g.val (outerIdx V u)) := fun u => by
            rw [← outerIdx_fpfRestrictSet V g hV u]
            exact (outerIdx_strictMono V).monotone.map_max
          unfold fpfChordsCross at hcr ⊢
          simp only [← hmin, ← hmax, hord]
          exact hcr

end FpfGraph

/-! ### Section 2: `baWord` multi-gap contraction & exact `connectedBCoeff` bridge -/

section BaWordContraction

/-- Alternating `BA` block word `[B, H_{ns 0}(A), B, H_{ns 1}(A), ..., B, H_{ns (k-1)}(A)]`. -/
def baWord {k : ℕ} (ns : Fin k → ℕ) : List (ℕ ⊕ Unit) :=
  (List.ofFn fun i : Fin k => [Sum.inr (), Sum.inl (ns i)]).flatten

/-- Alternating `AB` block word `[H_{ns 0}(A), B, H_{ns 1}(A), B, ..., H_{ns (k-1)}(A), B]`. -/
def abWord {k : ℕ} (ns : Fin k → ℕ) : List (ℕ ⊕ Unit) :=
  (List.ofFn fun i : Fin k => [Sum.inl (ns i), Sum.inr ()]).flatten

theorem mixedLen_baWord {k : ℕ} (ns : Fin k → ℕ) :
    mixedLen (baWord ns) = ∑ i : Fin k, (1 + ns i) := by
  induction k with
  | zero => simp [baWord, mixedLen]
  | succ m ih =>
    unfold baWord
    rw [List.ofFn_succ, List.flatten_cons, mixedLen_append, Fin.sum_univ_succ]
    simp only [mixedLen, add_zero]
    rw [← baWord, ih (fun i => ns i.succ)]

theorem mixedLen_abWord {k : ℕ} (ns : Fin k → ℕ) :
    mixedLen (abWord ns) = blockWordLen ns := by
  unfold blockWordLen
  induction k with
  | zero => simp [abWord, mixedLen]
  | succ m ih =>
    unfold abWord
    rw [List.ofFn_succ, List.flatten_cons, mixedLen_append, Fin.sum_univ_succ]
    simp only [mixedLen, add_zero]
    rw [← abWord, ih (fun i => ns i.succ)]

theorem bCount_baWord {k : ℕ} (ns : Fin k → ℕ) : bCount (baWord ns) = k := by
  induction k with
  | zero =>
    unfold bCount bPosSet baWord
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; exact Fin.elim0 (x.cast (by simp [mixedLen]))
  | succ m ih =>
    unfold baWord
    rw [List.ofFn_succ, List.flatten_cons, bCount_append, ← baWord, ih (fun i => ns i.succ)]
    have h1 : bCount [Sum.inr (), Sum.inl (ns 0)] = 1 := by
      have hsplit : ([Sum.inr (), Sum.inl (ns 0)] : List (ℕ ⊕ Unit)) = [Sum.inr ()] ++ [Sum.inl (ns 0)] := rfl
      rw [hsplit, bCount_append, bCount_inl, add_zero]
      unfold bCount bPosSet
      have hcard : (Finset.univ.filter fun x : Fin (mixedLen [Sum.inr ()]) => mixedColor [Sum.inr ()] x = 1) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hx : x.val < 1 := x.isLt
        change (if h : x.val < 1 then (1 : Fin 2) else _) = 1
        rw [dif_pos hx]
      rw [hcard, Finset.card_univ, Fintype.card_fin]; rfl
    omega

theorem bCount_abWord {k : ℕ} (ns : Fin k → ℕ) : bCount (abWord ns) = k := by
  induction k with
  | zero =>
    unfold bCount bPosSet abWord
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; exact Fin.elim0 (x.cast (by simp [mixedLen]))
  | succ m ih =>
    unfold abWord
    rw [List.ofFn_succ, List.flatten_cons, bCount_append, ← abWord, ih (fun i => ns i.succ)]
    have h1 : bCount [Sum.inl (ns 0), Sum.inr ()] = 1 := by
      have hsplit : ([Sum.inl (ns 0), Sum.inr ()] : List (ℕ ⊕ Unit)) = [Sum.inl (ns 0)] ++ [Sum.inr ()] := rfl
      rw [hsplit, bCount_append, bCount_inl, zero_add]
      unfold bCount bPosSet
      have hcard : (Finset.univ.filter fun x : Fin (mixedLen [Sum.inr ()]) => mixedColor [Sum.inr ()] x = 1) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hx : x.val < 1 := x.isLt
        change (if h : x.val < 1 then (1 : Fin 2) else _) = 1
        rw [dif_pos hx]
      rw [hcard, Finset.card_univ, Fintype.card_fin]; rfl
    omega

/-- `mixedAlg q (abWord ns)` equals the `AB` product `∏_{i < k} (H_{ns i}(A) * B)`. -/
theorem mixedAlg_abWord (q : ℝ) {k : ℕ} (ns : Fin k → ℕ) :
    mixedAlg q (abWord ns) = (List.ofFn fun i : Fin k => qHermiteAlg (c := 2) q (ns i) * genB2E).prod := by
  induction k with
  | zero => simp [abWord, mixedAlg]
  | succ m ih =>
    unfold abWord
    rw [List.ofFn_succ, List.flatten_cons, mixedAlg_append, List.ofFn_succ, List.prod_cons, ← abWord, ih]
    simp [mixedAlg, genB2E]

/-- Helper: `baWord (f ∘ finCycNext) = (Sum.inr () :: abWord (f ∘ Fin.succ)) ++ [Sum.inl (f 0)]`. -/
private theorem baWord_eq_inr_abWord_append : ∀ (m : ℕ) (f : Fin (m + 1) → ℕ),
    baWord (fun i => f (finCycNext i)) =
      (Sum.inr () :: abWord (fun i : Fin m => f i.succ)) ++ [Sum.inl (f 0)]
  | 0, f => by
      simp [baWord, abWord, List.ofFn_succ, finCycNext]
  | m + 1, f => by
      let g : Fin (m + 1) → ℕ := fun i => if i.val = 0 then f 0 else f i.succ
      have hg_cyc : ∀ i : Fin (m + 1), g (finCycNext i) = f (finCycNext i.succ) := by
        intro i
        dsimp only [g, finCycNext]
        by_cases hlt : i.val + 1 < m + 1
        · have h1 : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
          have h2 : (i.val + 1 + 1) % (m + 1 + 1) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
          rw [if_neg (by omega)]
          congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        · have heq : i.val + 1 = m + 1 := by have := i.isLt; omega
          have h1 : (i.val + 1) % (m + 1) = 0 := by rw [heq, Nat.mod_self]
          have h2 : (i.val + 1 + 1) % (m + 1 + 1) = 0 := by
            rw [show i.val + 1 + 1 = m + 1 + 1 by omega, Nat.mod_self]
          rw [if_pos (by omega)]
          congr 1; apply Fin.ext; simp only [Fin.val_zero, Fin.val_succ]; omega
      have hba : baWord (fun i => f (finCycNext i)) =
          [Sum.inr (), Sum.inl (f 1)] ++ baWord (fun i : Fin (m + 1) => g (finCycNext i)) := by
        unfold baWord
        rw [List.ofFn_succ, List.flatten_cons]
        dsimp only
        have h0 : finCycNext (0 : Fin (m + 2)) = 1 := by apply Fin.ext; simp [finCycNext]
        rw [h0]
        congr 1; congr 1; congr 1; funext i; rw [hg_cyc i]
      rw [hba, baWord_eq_inr_abWord_append m g]
      have hg0 : g 0 = f 0 := rfl
      have hgs : (fun i : Fin m => g i.succ) = (fun i : Fin m => f i.succ.succ) := by
        funext i; dsimp only [g]; rw [if_neg (by simp [Fin.val_succ])]
      rw [hg0, hgs]
      have hab : abWord (fun i : Fin (m + 1) => f i.succ) =
          [Sum.inl (f 1), Sum.inr ()] ++ abWord (fun i : Fin m => f i.succ.succ) := by
        unfold abWord; rw [List.ofFn_succ, List.flatten_cons]; rfl
      rw [hab]
      rfl

/-- Cyclic relation `synchronizedTrace (nativeQ q) (mixedAlg q (abWord ns)) = synchronizedTrace (nativeQ q) (mixedAlg q (baWord (ns ∘ finCycNext)))` for `k ≥ 1`. -/
theorem synchronizedTrace_abWord_eq_baWord {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ns : Fin (k + 1) → ℕ) :
    synchronizedTrace (nativeQ (canonicalHeatQ lam)) (mixedAlg (canonicalHeatQ lam) (abWord ns)) =
      synchronizedTrace (nativeQ (canonicalHeatQ lam))
        (mixedAlg (canonicalHeatQ lam) (baWord (fun i => ns (finCycNext i)))) := by
  let q := canonicalHeatQ lam
  have hQ : ∀ i j : Fin 2, nativeQ q i j ∈ Set.Icc (0 : ℝ) 1 :=
    nativeQ_mem_Icc (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  have hs : ∀ i j : Fin 2, nativeQ q i j = nativeQ q j i := nativeQ_symm q
  let tail : List (ℕ ⊕ Unit) := Sum.inr () :: abWord (fun i : Fin k => ns i.succ)
  have hab : abWord ns = Sum.inl (ns 0) :: tail := by
    unfold abWord tail; rw [List.ofFn_succ, List.flatten_cons]; rfl
  have hba : baWord (fun i => ns (finCycNext i)) = tail ++ [Sum.inl (ns 0)] :=
    baWord_eq_inr_abWord_append k ns
  rw [hab, hba, mixedAlg_append]
  have h1 : mixedAlg q (Sum.inl (ns 0) :: tail) = qHermiteAlg (c := 2) q (ns 0) * mixedAlg q tail := by
    simp [mixedAlg]
  have h2 : mixedAlg q [Sum.inl (ns 0)] = qHermiteAlg (c := 2) q (ns 0) := by simp [mixedAlg]
  rw [h1, h2]
  exact synchronized_trace_cyclic (nativeQ q) hQ hs _ _

/-- List-based `BA` prefix word `[(B, A^{n_0}), (B, A^{n_1}), ...]`. -/
def baList (ns : List ℕ) : List (ℕ ⊕ Unit) :=
  (ns.map fun n => [Sum.inr (), Sum.inl n]).flatten

theorem baList_ofFn {r : ℕ} (ns : Fin r → ℕ) : baList (List.ofFn ns) = baWord ns := by
  unfold baList baWord; rw [List.map_ofFn]; rfl

theorem bCount_baList (ns : List ℕ) : bCount (baList ns) = ns.length := by
  induction ns with
  | nil => unfold baList bCount bPosSet; simp [mixedLen]
  | cons n rest ih =>
    unfold baList at ih ⊢
    rw [List.map_cons, List.flatten_cons, bCount_append, ih]
    have h1 : bCount [Sum.inr (), Sum.inl n] = 1 := by
      have hs : ([Sum.inr (), Sum.inl n] : List (ℕ ⊕ Unit)) = [Sum.inr ()] ++ [Sum.inl n] := rfl
      rw [hs, bCount_append, bCount_inl, add_zero]
      unfold bCount bPosSet
      have hcard : (Finset.univ.filter fun x : Fin (mixedLen [Sum.inr ()]) => mixedColor [Sum.inr ()] x = 1) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hx : x.val < 1 := by simpa [mixedLen] using x.isLt
        change (if h : x.val < 1 then (1 : Fin 2) else _) = 1
        rw [dif_pos hx]
      rw [hcard, Finset.card_univ, Fintype.card_fin]; rfl
    simp [h1]; omega

theorem bCount_inr : bCount [Sum.inr ()] = 1 := by
  unfold bCount bPosSet
  have hcard : (Finset.univ.filter fun x : Fin (mixedLen [Sum.inr ()]) => mixedColor [Sum.inr ()] x = 1) = Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hx : x.val < 1 := by simpa [mixedLen] using x.isLt
    change (if h : x.val < 1 then (1 : Fin 2) else _) = 1
    rw [dif_pos hx]
  rw [hcard, Finset.card_univ, Fintype.card_fin]; rfl

/-- Chunked `B`-word `(cs.map (Sum.inr () :: ·)).flatten`. -/
def chunkWord (cs : List (List (ℕ ⊕ Unit))) : List (ℕ ⊕ Unit) :=
  (cs.map (Sum.inr () :: ·)).flatten

theorem chunkWord_append (cs₁ cs₂ : List (List (ℕ ⊕ Unit))) :
    chunkWord (cs₁ ++ cs₂) = chunkWord cs₁ ++ chunkWord cs₂ := by
  simp [chunkWord]

theorem bCount_chunkWord (cs : List (List (ℕ ⊕ Unit))) :
    bCount (chunkWord cs) = (cs.map fun w => 1 + bCount w).sum := by
  induction cs with
  | nil => unfold chunkWord bCount bPosSet; simp [mixedLen]
  | cons w rest ih =>
    unfold chunkWord at ih ⊢
    rw [List.map_cons, List.flatten_cons, bCount_append, ih, List.map_cons, List.sum_cons]
    have h1 : bCount (Sum.inr () :: w) = 1 + bCount w := by
      have hs : Sum.inr () :: w = [Sum.inr ()] ++ w := rfl
      rw [hs, bCount_append, bCount_inr]
    rw [h1]

/-- Offset (in `B`-index coordinates) of the `s`-th outer `B` in `chunkWord cs`. -/
def chunkBOffset (cs : List (List (ℕ ⊕ Unit))) (s : ℕ) : ℕ :=
  ((cs.take s).map fun w => 1 + bCount w).sum

theorem chunkBOffset_lt_bCount {cs : List (List (ℕ ⊕ Unit))} {s : ℕ} (hs : s < cs.length) :
    chunkBOffset cs s < bCount (chunkWord cs) := by
  rw [bCount_chunkWord]
  unfold chunkBOffset
  have hsplit : cs = cs.take s ++ cs[s] :: cs.drop (s + 1) := by
    have h1 := List.take_append_drop s cs
    have h2 : cs.drop s = cs[s] :: cs.drop (s + 1) := List.drop_eq_getElem_cons hs
    rw [← h2]; exact h1.symm
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem chunkBOffset_strictMono {cs : List (List (ℕ ⊕ Unit))} {s₁ s₂ : ℕ}
    (h12 : s₁ < s₂) (hs₂ : s₂ ≤ cs.length) :
    chunkBOffset cs s₁ < chunkBOffset cs s₂ := by
  unfold chunkBOffset
  have hsplit := (List.take_append_drop s₁ (cs.take s₂)).symm
  have htake : (cs.take s₂).take s₁ = cs.take s₁ := by rw [List.take_take, Nat.min_eq_left h12.le]
  rw [htake] at hsplit
  have hne : ((cs.take s₂).drop s₁) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_take, List.length_nil] at hlen
    omega
  obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
  rw [hsplit, hcons]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- Strict order-embedding of the `cs.length` outer `B`-indices into `Fin (bCount (chunkWord cs))`. -/
def chunkOuterBEmb (cs : List (List (ℕ ⊕ Unit))) :
    Fin cs.length ↪o Fin (bCount (chunkWord cs)) :=
  OrderEmbedding.ofStrictMono
    (fun s => ⟨chunkBOffset cs s.val, chunkBOffset_lt_bCount s.isLt⟩)
    (fun _ s₂ h => Fin.mk_lt_mk.mpr (chunkBOffset_strictMono h s₂.isLt.le))

/-- Predicate on `g : FpfInvolution (bCount (chunkWord cs))`:
every chunk `s < cs.length` is `B`-isolated (indices strictly inside `(offset s, offset s + 1 + bCount cs[s])`
pair within that same interval). -/
def chunksBIsolated (cs : List (List (ℕ ⊕ Unit)))
    (g : FpfInvolution (bCount (chunkWord cs))) : Prop :=
  ∀ (s : Fin cs.length) (b : Fin (bCount (chunkWord cs))),
    chunkBOffset cs s.val < b.val → b.val < chunkBOffset cs s.val + 1 + bCount (cs.get s) →
    chunkBOffset cs s.val < (g.val b).val ∧ (g.val b).val < chunkBOffset cs s.val + 1 + bCount (cs.get s)

/-- Every `b : Fin (bCount (chunkWord cs))` is either an outer `B` (`chunkOuterBEmb cs s`) or lies strictly
inside some chunk `s`. -/
private theorem chunk_bPos_cases (cs : List (List (ℕ ⊕ Unit))) (b : Fin (bCount (chunkWord cs))) :
    (∃ s : Fin cs.length, chunkOuterBEmb cs s = b) ∨
    (∃ s : Fin cs.length, chunkBOffset cs s.val < b.val ∧
      b.val < chunkBOffset cs s.val + 1 + bCount (cs.get s)) := by
  have hlt : b.val < (cs.map fun w => 1 + bCount w).sum := bCount_chunkWord cs ▸ b.isLt
  have haux : ∀ (l : List (List (ℕ ⊕ Unit))) (k : ℕ), k < (l.map fun w => 1 + bCount w).sum →
      ∃ s : Fin l.length, chunkBOffset l s.val ≤ k ∧ k < chunkBOffset l s.val + 1 + bCount (l.get s) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons w rest ih =>
      intro k hk
      simp only [List.map_cons, List.sum_cons] at hk
      by_cases h1 : k < 1 + bCount w
      · refine ⟨⟨0, Nat.succ_pos _⟩, ?_, ?_⟩
        · simp [chunkBOffset]
        · simp [chunkBOffset]; omega
      · obtain ⟨s, hs1, hs2⟩ := ih (k - (1 + bCount w)) (by omega)
        refine ⟨s.succ, ?_, ?_⟩
        · have hoff : chunkBOffset (w :: rest) s.succ.val = 1 + bCount w + chunkBOffset rest s.val := by
            simp [chunkBOffset]
          rw [hoff]; omega
        · have hoff : chunkBOffset (w :: rest) s.succ.val = 1 + bCount w + chunkBOffset rest s.val := by
            simp [chunkBOffset]
          have hget : (w :: rest).get s.succ = rest.get s := rfl
          rw [hoff, hget]; omega
  obtain ⟨s, hs1, hs2⟩ := haux cs b.val hlt
  by_cases heq : chunkBOffset cs s.val = b.val
  · exact Or.inl ⟨s, Fin.ext heq⟩
  · exact Or.inr ⟨s, lt_of_le_of_ne hs1 heq, hs2⟩

/-- When `chunksBIsolated cs g` holds, the outer `B`-indices are closed under `g`. -/
private theorem chunksBIsolated_outer_closed (cs : List (List (ℕ ⊕ Unit)))
    (g : FpfInvolution (bCount (chunkWord cs))) (hiso : chunksBIsolated cs g) (s : Fin cs.length) :
    ∃ t : Fin cs.length, chunkOuterBEmb cs t = g.val (chunkOuterBEmb cs s) := by
  rcases chunk_bPos_cases cs (g.val (chunkOuterBEmb cs s)) with ⟨t, ht⟩ | ⟨t, ht1, ht2⟩
  · exact ⟨t, ht⟩
  · exfalso
    have hback := hiso t (g.val (chunkOuterBEmb cs s)) ht1 ht2
    rw [g.property.1] at hback
    change chunkBOffset cs t.val < chunkBOffset cs s.val ∧
      chunkBOffset cs s.val < chunkBOffset cs t.val + 1 + bCount (cs.get t) at hback
    have hlt_ts : t < s := by
      by_contra hge
      have hle : s ≤ t := le_of_not_gt hge
      rcases lt_or_eq_of_le hle with hst | rfl
      · exact absurd (chunkBOffset_strictMono hst t.isLt.le) (not_lt.mpr hback.1.le)
      · exact lt_irrefl _ hback.1
    have hstep : chunkBOffset cs t.val + 1 + bCount (cs.get t) ≤ chunkBOffset cs s.val := by
      have hsucc_le : t.val + 1 ≤ s.val := Nat.succ_le_of_lt hlt_ts
      have h1 : chunkBOffset cs (t.val + 1) = chunkBOffset cs t.val + 1 + bCount (cs.get t) := by
        unfold chunkBOffset
        rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append]
        simp [List.get_eq_getElem]; omega
      rw [← h1]
      rcases lt_or_eq_of_le hsucc_le with hlt | heq
      · exact (chunkBOffset_strictMono hlt s.isLt.le).le
      · rw [heq]
    omega

/-- Restriction of a chunk-isolated `B`-involution `g` to the `cs.length` outer `B`-indices. -/
def chunkOuterRestriction (cs : List (List (ℕ ⊕ Unit)))
    (g : FpfInvolution (bCount (chunkWord cs))) (hiso : chunksBIsolated cs g) :
    FpfInvolution cs.length :=
  ⟨fun s => (chunksBIsolated_outer_closed cs g hiso s).choose,
   ⟨fun s => (chunkOuterBEmb cs).injective (by
      rw [(chunksBIsolated_outer_closed cs g hiso _).choose_spec,
        (chunksBIsolated_outer_closed cs g hiso s).choose_spec, g.property.1]),
    fun s h => g.property.2 (chunkOuterBEmb cs s) (by
      have h1 := congrArg (chunkOuterBEmb cs) h
      rwa [(chunksBIsolated_outer_closed cs g hiso s).choose_spec] at h1)⟩⟩

theorem chunkOuterBEmb_chunkOuterRestriction (cs : List (List (ℕ ⊕ Unit)))
    (g : FpfInvolution (bCount (chunkWord cs))) (hiso : chunksBIsolated cs g) (s : Fin cs.length) :
    chunkOuterBEmb cs ((chunkOuterRestriction cs g hiso).val s) = g.val (chunkOuterBEmb cs s) :=
  (chunksBIsolated_outer_closed cs g hiso s).choose_spec

/-- Combined predicate on `FpfInvolution (bCount (chunkWord cs))`:
all chunks are `B`-isolated AND the outer `B`-restriction satisfies `P`. -/
def chunksPred (cs : List (List (ℕ ⊕ Unit))) (P : FpfInvolution cs.length → Prop)
    (g : FpfInvolution (bCount (chunkWord cs))) : Prop :=
  ∃ hiso : chunksBIsolated cs g, P (chunkOuterRestriction cs g hiso)

/-- Helper: `chunkWord` of singleton `A`-chunks `[Sum.inl (ns 0)], ...` equals `baList ns`. -/
theorem chunkWord_map_inl (ns : List ℕ) :
    chunkWord (ns.map fun n => [Sum.inl n]) = baList ns := by
  induction ns with
  | nil => simp [chunkWord, baList]
  | cons n rest ih => simp [chunkWord, baList] at ih ⊢; exact ih

/-- Helper: `bCount` of `wsL ++ wsM ++ wsR` vs `wsL ++ wsR` and `bExtPosEmb` on `bCount` coordinates. -/
theorem bPosEmb_append_left (ws₁ ws₂ : List (ℕ ⊕ Unit)) (i : Fin (bCount ws₁)) :
    (bPosEmb (ws₁ ++ ws₂) ⟨i.val, lt_of_lt_of_eq (lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) (bCount_append ws₁ ws₂).symm⟩).val =
      (bPosEmb ws₁ i).val := by
  let n₁ := mixedLen ws₁
  let n₂ := mixedLen ws₂
  let hlen : mixedLen (ws₁ ++ ws₂) = n₁ + n₂ := mixedLen_append ws₁ ws₂
  let hbc : bCount (ws₁ ++ ws₂) = bCount ws₁ + bCount ws₂ := bCount_append ws₁ ws₂
  let f : Fin (bCount ws₁ + bCount ws₂) → Fin (mixedLen (ws₁ ++ ws₂)) := fun k =>
    if hk : k.val < bCount ws₁ then
      ⟨(bPosEmb ws₁ ⟨k.val, hk⟩).val, lt_of_lt_of_eq (lt_of_lt_of_le (bPosEmb ws₁ ⟨k.val, hk⟩).isLt (Nat.le_add_right _ _)) hlen.symm⟩
    else
      ⟨n₁ + (bPosEmb ws₂ ⟨k.val - bCount ws₁, by omega⟩).val,
        lt_of_lt_of_eq (Nat.add_lt_add_left (bPosEmb ws₂ ⟨k.val - bCount ws₁, by omega⟩).isLt n₁) hlen.symm⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    dsimp only [f]
    by_cases ha : a.val < bCount ws₁ <;> by_cases hb : b.val < bCount ws₁
    · rw [dif_pos ha, dif_pos hb]; exact Fin.mk_lt_mk.mpr ((bPosEmb ws₁).strictMono (Fin.mk_lt_mk.mpr hab))
    · rw [dif_pos ha, dif_neg hb]; have h1 := (bPosEmb ws₁ ⟨a.val, ha⟩).isLt; exact Fin.mk_lt_mk.mpr (by omega)
    · exfalso; omega
    · rw [dif_neg ha, dif_neg hb]
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left ((bPosEmb ws₂).strictMono (Fin.mk_lt_mk.mpr (by omega))) n₁)
  let emb : Fin (bCount (ws₁ ++ ws₂)) ↪o Fin (mixedLen (ws₁ ++ ws₂)) :=
    OrderEmbedding.ofStrictMono (fun k => f (k.cast hbc)) (hf_mono.comp (Fin.castOrderIso hbc).strictMono)
  have hmem_emb : ∀ k, emb k ∈ bPosSet (ws₁ ++ ws₂) := fun k => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change mixedColor (ws₁ ++ ws₂) (f (k.cast hbc)) = 1
    dsimp only [f]
    split_ifs with hk
    · rw [mixedColor_append_left ws₁ ws₂ _ (bPosEmb ws₁ ⟨(k.cast hbc).val, hk⟩).isLt]; exact bPosEmb_color ws₁ _
    · rw [mixedColor_append_right ws₁ ws₂ _ (Nat.le_add_right _ _)]
      have heq : (⟨n₁ + (bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩).val - mixedLen ws₁, by
          have := (bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩).isLt; dsimp only [n₁]; omega⟩ : Fin n₂) =
          bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩ := Fin.ext (by dsimp only [n₁]; omega)
      rw [heq]; exact bPosEmb_color ws₂ _
  have heq_emb := Finset.orderEmbOfFin_unique (s := bPosSet (ws₁ ++ ws₂)) (h := rfl) (f := emb) hmem_emb emb.strictMono
  have hpt := congrArg Fin.val (congrFun heq_emb ⟨i.val, lt_of_lt_of_eq (lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) hbc.symm⟩)
  change (f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩).val = _ at hpt
  dsimp only [f] at hpt; rw [dif_pos i.isLt] at hpt; exact hpt.symm

theorem bPosEmb_append_right (ws₁ ws₂ : List (ℕ ⊕ Unit)) (j : Fin (bCount ws₂)) :
    (bPosEmb (ws₁ ++ ws₂) ⟨bCount ws₁ + j.val, lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt _) (bCount_append ws₁ ws₂).symm⟩).val =
      mixedLen ws₁ + (bPosEmb ws₂ j).val := by
  let n₁ := mixedLen ws₁
  let n₂ := mixedLen ws₂
  let hlen : mixedLen (ws₁ ++ ws₂) = n₁ + n₂ := mixedLen_append ws₁ ws₂
  let hbc : bCount (ws₁ ++ ws₂) = bCount ws₁ + bCount ws₂ := bCount_append ws₁ ws₂
  let f : Fin (bCount ws₁ + bCount ws₂) → Fin (mixedLen (ws₁ ++ ws₂)) := fun k =>
    if hk : k.val < bCount ws₁ then
      ⟨(bPosEmb ws₁ ⟨k.val, hk⟩).val, lt_of_lt_of_eq (lt_of_lt_of_le (bPosEmb ws₁ ⟨k.val, hk⟩).isLt (Nat.le_add_right _ _)) hlen.symm⟩
    else
      ⟨n₁ + (bPosEmb ws₂ ⟨k.val - bCount ws₁, by omega⟩).val,
        lt_of_lt_of_eq (Nat.add_lt_add_left (bPosEmb ws₂ ⟨k.val - bCount ws₁, by omega⟩).isLt n₁) hlen.symm⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    dsimp only [f]
    by_cases ha : a.val < bCount ws₁ <;> by_cases hb : b.val < bCount ws₁
    · rw [dif_pos ha, dif_pos hb]; exact Fin.mk_lt_mk.mpr ((bPosEmb ws₁).strictMono (Fin.mk_lt_mk.mpr hab))
    · rw [dif_pos ha, dif_neg hb]; have h1 := (bPosEmb ws₁ ⟨a.val, ha⟩).isLt; exact Fin.mk_lt_mk.mpr (by omega)
    · exfalso; omega
    · rw [dif_neg ha, dif_neg hb]
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left ((bPosEmb ws₂).strictMono (Fin.mk_lt_mk.mpr (by omega))) n₁)
  let emb : Fin (bCount (ws₁ ++ ws₂)) ↪o Fin (mixedLen (ws₁ ++ ws₂)) :=
    OrderEmbedding.ofStrictMono (fun k => f (k.cast hbc)) (hf_mono.comp (Fin.castOrderIso hbc).strictMono)
  have hmem_emb : ∀ k, emb k ∈ bPosSet (ws₁ ++ ws₂) := fun k => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change mixedColor (ws₁ ++ ws₂) (f (k.cast hbc)) = 1
    dsimp only [f]
    split_ifs with hk
    · rw [mixedColor_append_left ws₁ ws₂ _ (bPosEmb ws₁ ⟨(k.cast hbc).val, hk⟩).isLt]; exact bPosEmb_color ws₁ _
    · rw [mixedColor_append_right ws₁ ws₂ _ (Nat.le_add_right _ _)]
      have heq : (⟨n₁ + (bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩).val - mixedLen ws₁, by
          have := (bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩).isLt; dsimp only [n₁]; omega⟩ : Fin n₂) =
          bPosEmb ws₂ ⟨(k.cast hbc).val - bCount ws₁, by omega⟩ := Fin.ext (by dsimp only [n₁]; omega)
      rw [heq]; exact bPosEmb_color ws₂ _
  have heq_emb := Finset.orderEmbOfFin_unique (s := bPosSet (ws₁ ++ ws₂)) (h := rfl) (f := emb) hmem_emb emb.strictMono
  have hpt := congrArg Fin.val (congrFun heq_emb ⟨bCount ws₁ + j.val, lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt _) hbc.symm⟩)
  change (f ⟨bCount ws₁ + j.val, Nat.add_lt_add_left j.isLt _⟩).val = _ at hpt
  dsimp only [f] at hpt; rw [dif_neg (by omega)] at hpt
  have hj' : (⟨bCount ws₁ + j.val - bCount ws₁, by omega⟩ : Fin (bCount ws₂)) = j := Fin.ext (by dsimp only; omega)
  rw [hj'] at hpt; exact hpt.symm

/-- Exact correspondence between `bIsolated` on `wsL ++ wsM ++ wsR` and interval isolation of
`[bCount wsL, bCount wsL + bCount wsM)` in `bRestriction (wsL ++ wsM ++ wsR) f hf`! -/
private theorem bIsolated_iff_bRestriction_interval (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)))
    (hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f) :
    bIsolated wsL wsM wsR f ↔
      ∀ b : Fin (bCount (wsL ++ wsM ++ wsR)),
        bCount wsL ≤ b.val → b.val < bCount wsL + bCount wsM →
        bCount wsL ≤ ((bRestriction (wsL ++ wsM ++ wsR) f hf).val b).val ∧
          ((bRestriction (wsL ++ wsM ++ wsR) f hf).val b).val < bCount wsL + bCount wsM := by
  let wA := wsL ++ wsM ++ wsR
  have hbcLM : bCount (wsL ++ wsM) = bCount wsL + bCount wsM := bCount_append wsL wsM
  have hbcA : bCount wA = bCount wsL + bCount wsM + bCount wsR := by
    dsimp only [wA]; rw [bCount_append, bCount_append]
  have hmid_iff : ∀ b : Fin (bCount wA),
      isInMid (mixedLen wsL) (mixedLen wsM) (bPosEmb wA b) ↔
        bCount wsL ≤ b.val ∧ b.val < bCount wsL + bCount wsM := by
    intro b
    unfold isInMid
    by_cases h1 : b.val < bCount wsL
    · have hval : (bPosEmb wA b).val = (bPosEmb wsL ⟨b.val, h1⟩).val := by
        have hA1 := bPosEmb_append_left (wsL ++ wsM) wsR ⟨b.val, by rw [hbcLM]; omega⟩
        have hA2 := bPosEmb_append_left wsL wsM ⟨b.val, h1⟩
        have hb1 : (⟨b.val, lt_of_lt_of_eq (lt_of_lt_of_le (show b.val < bCount (wsL ++ wsM) by rw [hbcLM]; omega)
            (Nat.le_add_right _ _)) (bCount_append (wsL ++ wsM) wsR).symm⟩ : Fin (bCount wA)) = b := Fin.ext rfl
        rw [hb1] at hA1
        have hb2 : (⟨b.val, lt_of_lt_of_eq (lt_of_lt_of_le h1 (Nat.le_add_right _ _)) (bCount_append wsL wsM).symm⟩ :
            Fin (bCount (wsL ++ wsM))) = ⟨b.val, by rw [hbcLM]; omega⟩ := Fin.ext rfl
        rw [hb2] at hA2
        exact hA1.trans hA2
      have hlt := (bPosEmb wsL ⟨b.val, h1⟩).isLt
      rw [hval]; omega
    · by_cases h2 : b.val < bCount wsL + bCount wsM
      · have hval : (bPosEmb wA b).val = mixedLen wsL + (bPosEmb wsM ⟨b.val - bCount wsL, by omega⟩).val := by
          have hA1 := bPosEmb_append_left (wsL ++ wsM) wsR ⟨b.val, by rw [hbcLM]; omega⟩
          have hA2 := bPosEmb_append_right wsL wsM ⟨b.val - bCount wsL, by omega⟩
          have hb1 : (⟨b.val, lt_of_lt_of_eq (lt_of_lt_of_le (show b.val < bCount (wsL ++ wsM) by rw [hbcLM]; omega)
              (Nat.le_add_right _ _)) (bCount_append (wsL ++ wsM) wsR).symm⟩ : Fin (bCount wA)) = b := Fin.ext rfl
          rw [hb1] at hA1
          have hb2 : (⟨bCount wsL + (b.val - bCount wsL), lt_of_lt_of_eq (Nat.add_lt_add_left (show b.val - bCount wsL < bCount wsM by omega) _)
              (bCount_append wsL wsM).symm⟩ : Fin (bCount (wsL ++ wsM))) = ⟨b.val, by rw [hbcLM]; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hb2] at hA2
          exact hA1.trans hA2
        have hlt := (bPosEmb wsM ⟨b.val - bCount wsL, by omega⟩).isLt
        rw [hval]; omega
      · have hval : (bPosEmb wA b).val = mixedLen (wsL ++ wsM) + (bPosEmb wsR ⟨b.val - bCount (wsL ++ wsM), by omega⟩).val := by
          have hA := bPosEmb_append_right (wsL ++ wsM) wsR ⟨b.val - bCount (wsL ++ wsM), by omega⟩
          have hb1 : (⟨bCount (wsL ++ wsM) + (b.val - bCount (wsL ++ wsM)),
              lt_of_lt_of_eq (Nat.add_lt_add_left (show b.val - bCount (wsL ++ wsM) < bCount wsR by omega) _)
                (bCount_append (wsL ++ wsM) wsR).symm⟩ : Fin (bCount wA)) = b :=
            Fin.ext (by dsimp only; omega)
          rw [hb1] at hA; exact hA
        rw [hval, mixedLen_append]; omega
  constructor
  · intro hiso b hb1 hb2
    have h1 := hiso (bPosEmb wA b) ((hmid_iff b).mpr ⟨hb1, hb2⟩) (bPosEmb_color wA b)
    rw [← bPosEmb_bRestriction wA f hf b] at h1
    exact (hmid_iff _).mp h1
  · intro hbr x hxmid hx1
    have hxmem : x ∈ (bPosSet wA : Set (Fin (mixedLen wA))) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
    rw [← Finset.range_orderEmbOfFin (bPosSet wA) rfl] at hxmem
    obtain ⟨b, hb⟩ := Set.mem_range.mp hxmem
    have hbx : bPosEmb wA b = x := hb
    rw [← hbx] at hxmid ⊢
    obtain ⟨hb1, hb2⟩ := (hmid_iff b).mp hxmid
    have h2 := hbr b hb1 hb2
    rw [← bPosEmb_bRestriction wA f hf b]
    exact (hmid_iff _).mpr h2

/-- Relating `bRestrictionExt` on `wsL ++ wsM ++ wsR` to `bRestriction` on `wsL ++ wsM ++ wsR`! -/
private theorem extBIdx_bRestrictionExt (wsL wsM wsR : List (ℕ ⊕ Unit))
    (f : FpfInvolution (mixedLen (wsL ++ wsM ++ wsR)))
    (hf : fpfMatches (mixedColor (wsL ++ wsM ++ wsR)) f)
    (hiso : bIsolated wsL wsM wsR f) (k : Fin (bCount (wsL ++ wsR))) :
    let hbcLR : bCount (wsL ++ wsR) = bCount wsL + bCount wsR := bCount_append wsL wsR
    let hbcA : bCount (wsL ++ wsM ++ wsR) = bCount wsL + bCount wsM + bCount wsR := by
      rw [bCount_append, bCount_append]
    let extBIdx : Fin (bCount (wsL ++ wsR)) → Fin (bCount (wsL ++ wsM ++ wsR)) := fun i =>
      if hi : i.val < bCount wsL then ⟨i.val, by omega⟩
      else ⟨i.val + bCount wsM, by omega⟩
    extBIdx ((bRestrictionExt wsL wsM wsR f hf hiso).val k) =
      (bRestriction (wsL ++ wsM ++ wsR) f hf).val (extBIdx k) := by
  intro hbcLR hbcA extBIdx
  let wA := wsL ++ wsM ++ wsR
  have hbcLM : bCount (wsL ++ wsM) = bCount wsL + bCount wsM := bCount_append wsL wsM
  have hemb_eq : ∀ i : Fin (bCount (wsL ++ wsR)), bExtPosEmb wsL wsM wsR i = bPosEmb wA (extBIdx i) := by
    have hmono : StrictMono (fun i => bPosEmb wA (extBIdx i)) := by
      intro a b hab
      apply (bPosEmb wA).strictMono
      dsimp only [extBIdx]
      split_ifs with ha hb hb
      · exact Fin.mk_lt_mk.mpr hab
      · exact Fin.mk_lt_mk.mpr (by omega)
      · exfalso; omega
      · exact Fin.mk_lt_mk.mpr (by omega)
    have hmem : ∀ i : Fin (bCount (wsL ++ wsR)), bPosEmb wA (extBIdx i) ∈ bExtPosSet wsL wsM wsR := fun i => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, bPosEmb_color wA _⟩
      dsimp only [extBIdx]
      split_ifs with hi
      · have hval : (bPosEmb wA ⟨i.val, by dsimp only [wA]; omega⟩).val = (bPosEmb wsL ⟨i.val, hi⟩).val := by
          have h1 := bPosEmb_append_left (wsL ++ wsM) wsR ⟨i.val, by omega⟩
          have h2 := bPosEmb_append_left wsL wsM ⟨i.val, hi⟩
          have he1 : (⟨i.val, lt_of_lt_of_eq (lt_of_lt_of_le (show i.val < bCount (wsL ++ wsM) by omega)
              (Nat.le_add_right _ _)) (bCount_append (wsL ++ wsM) wsR).symm⟩ : Fin (bCount wA)) =
              ⟨i.val, by dsimp only [wA]; omega⟩ := Fin.ext rfl
          have he2 : (⟨i.val, lt_of_lt_of_eq (lt_of_lt_of_le hi (Nat.le_add_right _ _))
              (bCount_append wsL wsM).symm⟩ : Fin (bCount (wsL ++ wsM))) = ⟨i.val, by omega⟩ := Fin.ext rfl
          rw [he1] at h1; rw [he2] at h2; exact h1.trans h2
        intro hmid; have := (bPosEmb wsL ⟨i.val, hi⟩).isLt; dsimp only [isInMid] at hmid; omega
      · have hval : (bPosEmb wA ⟨i.val + bCount wsM, by dsimp only [wA]; omega⟩).val =
            mixedLen (wsL ++ wsM) + (bPosEmb wsR ⟨i.val - bCount wsL, by omega⟩).val := by
          have h1 := bPosEmb_append_right (wsL ++ wsM) wsR ⟨i.val - bCount wsL, by omega⟩
          have he1 : (⟨bCount (wsL ++ wsM) + (i.val - bCount wsL),
              lt_of_lt_of_eq (Nat.add_lt_add_left (show i.val - bCount wsL < bCount wsR by omega) _)
                (bCount_append (wsL ++ wsM) wsR).symm⟩ : Fin (bCount wA)) =
              ⟨i.val + bCount wsM, by dsimp only [wA]; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he1] at h1; exact h1
        intro hmid; dsimp only [isInMid] at hmid; have hml := mixedLen_append wsL wsM; omega
    have huniq := Finset.orderEmbOfFin_unique (s := bExtPosSet wsL wsM wsR) (h := card_bExtPosSet wsL wsM wsR)
      (f := OrderEmbedding.ofStrictMono (fun i => bPosEmb wA (extBIdx i)) hmono) hmem hmono
    intro i; exact (congrFun huniq i).symm
  apply (bPosEmb wA).injective
  rw [← hemb_eq, bExtPosEmb_bRestrictionExt wsL wsM wsR f hf hiso k, hemb_eq, bPosEmb_bRestriction wA f hf]

open Classical in
/-- **Multi-gap contraction on `chunkWord`** -/
private theorem fpfMixedWickSumB_chunks_aux (q : ℝ) :
    ∀ (csR : List (List (ℕ ⊕ Unit))) (csL : List ℕ)
      (P : FpfInvolution (csL.length + csR.length) → Prop),
      let cs : List (List (ℕ ⊕ Unit)) := (csL.map fun n => [Sum.inl n]) ++ csR
      have hlen : cs.length = csL.length + csR.length := by simp [cs]
      fpfMixedWickSumB q (chunkWord cs)
        (chunksPred cs (fun g => P (castFpf hlen g))) =
      ∑ ns ∈ (Fintype.piFinset fun s : Fin csR.length => Finset.range (mixedLen (csR.get s) + 1)),
        (∏ s : Fin csR.length, openLegWeight q (csR.get s) (ns s)) *
          fpfMixedWickSumB q (baList (csL ++ List.ofFn ns))
            (fun g => P (castFpf (by rw [bCount_baList, List.length_append, List.length_ofFn]) g)) := by
  intro csR
  induction csR with
  | nil =>
    intro csL P
    dsimp only
    have hpi : (Fintype.piFinset fun s : Fin ([] : List (List (ℕ ⊕ Unit))).length =>
        Finset.range (mixedLen ([].get s) + 1)) = {Fin.elim0} := by
      ext ns; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext s; exact Fin.elim0 s
      · intro _ s; exact Fin.elim0 s
    have hprod1 : (∏ s : Fin ([] : List (List (ℕ ⊕ Unit))).length, openLegWeight q ([].get s) (Fin.elim0 s)) = 1 :=
      Finset.prod_eq_one fun s _ => Fin.elim0 s
    rw [hpi, Finset.sum_singleton, hprod1, one_mul]
    have hword : chunkWord ((csL.map fun n => [Sum.inl n]) ++ []) = baList (csL ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ)) := by
      rw [List.append_nil, chunkWord_map_inl, List.ofFn_zero, List.append_nil]
    unfold fpfMixedWickSumB
    let cs0 : List (List (ℕ ⊕ Unit)) := (csL.map fun n => [Sum.inl n]) ++ []
    have hL : chunkWord cs0 = baList csL := by
      dsimp only [cs0]; rw [List.append_nil, chunkWord_map_inl]
    have hlen_nil : cs0.length = csL.length + ([] : List (List (ℕ ⊕ Unit))).length := by
      simp [cs0]
    have hbc_nil : bCount (chunkWord cs0) =
        csL.length + ([] : List (List (ℕ ⊕ Unit))).length := by
      rw [hL, bCount_baList]; simp
    have hPred : ∀ g : FpfInvolution (bCount (chunkWord cs0)),
        chunksPred cs0 (fun h => P (castFpf hlen_nil h)) g ↔
        P (castFpf hbc_nil g) := by
      intro g
      have htriv : chunksBIsolated cs0 g := by
        intro s b hb1 hb2
        have hbc0 : bCount (cs0.get s) = 0 := by
          have hs : s.val < csL.length := by have := s.isLt; simp [cs0] at this; exact this
          simp only [cs0, List.append_nil, List.get_eq_getElem, List.getElem_map]
          exact bCount_inl _
        rw [hbc0] at hb2; omega
      have hrest_eq : castFpf hlen_nil (chunkOuterRestriction cs0 g htriv) = castFpf hbc_nil g := by
        apply Subtype.ext; funext s
        have hemb_id : ∀ t : Fin cs0.length, (chunkOuterBEmb cs0 t).val = t.val := by
          intro t
          change chunkBOffset cs0 t.val = t.val
          have ht_le : t.val ≤ csL.length := by have := t.isLt; simp [cs0] at this; omega
          have heq_l : cs0 = csL.map fun n => [Sum.inl n] := List.append_nil _
          generalize t.val = n at ht_le ⊢
          rw [heq_l]
          unfold chunkBOffset
          have htake : (csL.map fun k : ℕ => ([Sum.inl k] : List (ℕ ⊕ Unit))).take n =
              (csL.take n).map fun k : ℕ => ([Sum.inl k] : List (ℕ ⊕ Unit)) :=
            List.map_take.symm
          rw [htake, List.map_map]
          have hconst : ((csL.take n).map ((fun w => 1 + bCount w) ∘ fun k : ℕ => ([Sum.inl k] : List (ℕ ⊕ Unit)))) =
              List.replicate (csL.take n).length 1 := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            simp [bCount_inl]
          rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, List.length_take, Nat.min_eq_left ht_le]
        apply Fin.ext
        have h1 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction cs0 g htriv (s.cast hlen_nil.symm))
        rw [hemb_id] at h1
        have harg : chunkOuterBEmb cs0 (s.cast hlen_nil.symm) = s.cast hbc_nil.symm :=
          Fin.ext (by rw [hemb_id]; rfl)
        rw [harg] at h1
        simpa [castFpf_apply] using h1
      constructor
      · rintro ⟨hiso, hP⟩
        have : chunkOuterRestriction cs0 g hiso = chunkOuterRestriction cs0 g htriv := rfl
        rw [this] at hP; rwa [← hrest_eq]
      · intro hP; refine ⟨htriv, ?_⟩; dsimp only; rwa [hrest_eq]
    have haux_eq : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂)
        (P₁ : FpfInvolution (bCount w₁) → Prop) (P₂ : FpfInvolution (bCount w₂) → Prop),
        (∀ g, P₁ g ↔ P₂ (castFpf (by rw [hw]) g)) →
        (∑ f : FpfInvolution (mixedLen w₁), if hf : fpfMatches (mixedColor w₁) f then
          if noIntraMixed w₁ f ∧ P₁ (bRestriction w₁ f hf) then fpfCrossWeight (nativeQ q) (mixedColor w₁) f else 0 else 0) =
        (∑ f : FpfInvolution (mixedLen w₂), if hf : fpfMatches (mixedColor w₂) f then
          if noIntraMixed w₂ f ∧ P₂ (bRestriction w₂ f hf) then fpfCrossWeight (nativeQ q) (mixedColor w₂) f else 0 else 0) := by
      intro w₁ w₂ hw P₁ P₂ hiff
      subst hw
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor w₁) f
      · rw [dif_pos hf, dif_pos hf]
        by_cases h1 : noIntraMixed w₁ f ∧ P₁ (bRestriction w₁ f hf)
        · rw [if_pos h1, if_pos ⟨h1.1, (hiff _).mp h1.2⟩]
        · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, (hiff _).mpr h2.2⟩)]
      · rw [dif_neg hf, dif_neg hf]
    have hbc_nil_r : bCount (baList (csL ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ))) =
        csL.length + ([] : List (List (ℕ ⊕ Unit))).length := by
      rw [bCount_baList, List.length_append, List.length_ofFn, List.length_nil]
    refine haux_eq hword
      (chunksPred cs0 (fun g => P (castFpf hlen_nil g)))
      (fun g => P (castFpf hbc_nil_r g)) fun g => ?_
    rw [hPred g]
    have hcast_eq : castFpf hbc_nil g = castFpf hbc_nil_r (castFpf (by rw [hword]) g) := by
      apply Subtype.ext; funext s; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
    rw [hcast_eq]
  | cons gChunk rest ih =>
    intro csL P
    dsimp only
    let cs := (csL.map fun n => [Sum.inl n]) ++ gChunk :: rest
    let wsL := baList csL ++ [Sum.inr ()]
    let wsR := chunkWord rest
    have hword_split : chunkWord cs = wsL ++ gChunk ++ wsR := by
      dsimp only [cs, wsL, wsR]
      rw [chunkWord_append, chunkWord_map_inl, chunkWord, List.map_cons, List.flatten_cons, List.append_assoc]
      simp only [List.cons_append, List.append_assoc]
      rfl
    have hbc_wsL : bCount wsL = csL.length + 1 := by
      dsimp only [wsL]; rw [bCount_append, bCount_baList, bCount_inr]
    have hbc_csL_off : ∀ s : ℕ, s ≤ csL.length → chunkBOffset cs s = s := by
      intro s hs
      dsimp only [cs, chunkBOffset]
      rw [List.take_append_of_le_length (by simp [hs]), ← List.map_take, List.map_map]
      have hconst : ((csL.take s).map ((fun w => 1 + bCount w) ∘ fun n => [Sum.inl n])) =
          List.replicate (csL.take s).length 1 := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_; simp [bCount_inl]
      rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, List.length_take, Nat.min_eq_left hs]
    -- Define the external predicate `Pext` on `FpfInvolution (bCount (wsL ++ wsR))`:
    -- it is literally `chunksPred ((csL.map [inl]) ++ [[]] ++ rest)` (since `bCount [] = 0`),
    -- OR equivalently `chunksPred (((csL ++ [0]).map [inl]) ++ rest)`!
    let csExt := ((csL ++ [0]).map fun n => [Sum.inl n]) ++ rest
    have hbc_ext : bCount (wsL ++ wsR) = bCount (chunkWord csExt) := by
      dsimp only [csExt, wsL, wsR]
      rw [bCount_append, bCount_append, bCount_baList, bCount_inr, chunkWord_append, bCount_append,
        chunkWord_map_inl, bCount_baList, List.length_append, List.length_singleton]
    have hlen_ext : csExt.length = csL.length + (gChunk :: rest).length := by
      dsimp only [csExt]; simp
    let Pext : FpfInvolution (bCount (wsL ++ wsR)) → Prop := fun h =>
      chunksPred csExt (fun hOut => P (castFpf hlen_ext hOut)) (castFpf hbc_ext h)
    -- Step 1: Rewrite LHS as `fpfBIsolatedSum q wsL gChunk wsR Pext`!
    have hstep1 : fpfMixedWickSumB q (chunkWord cs)
        (chunksPred cs (fun hOut => P (castFpf (by simp [cs]) hOut))) =
        fpfBIsolatedSum q wsL gChunk wsR Pext := by
      -- First rewrite `chunkWord cs` to `wsL ++ gChunk ++ wsR`
      have htr : fpfMixedWickSumB q (chunkWord cs)
          (chunksPred cs (fun hOut => P (castFpf (by simp [cs]) hOut))) =
          fpfMixedWickSumB q (wsL ++ gChunk ++ wsR)
            (fun h => chunksPred cs (fun hOut => P (castFpf (by simp [cs]) hOut)) (castFpf (congrArg bCount hword_split.symm) h)) := by
        unfold fpfMixedWickSumB
        have haux : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂) (Q : FpfInvolution (bCount w₁) → Prop),
            (∑ f : FpfInvolution (mixedLen w₁), if hf : fpfMatches (mixedColor w₁) f then
              if noIntraMixed w₁ f ∧ Q (bRestriction w₁ f hf) then fpfCrossWeight (nativeQ q) (mixedColor w₁) f else 0 else 0) =
            (∑ f : FpfInvolution (mixedLen w₂), if hf : fpfMatches (mixedColor w₂) f then
              if noIntraMixed w₂ f ∧ Q (castFpf (by rw [hw]) (bRestriction w₂ f hf)) then fpfCrossWeight (nativeQ q) (mixedColor w₂) f else 0 else 0) := by
          intro w₁ w₂ hw Q; subst hw; rfl
        exact haux hword_split _
      rw [htr]
      unfold fpfMixedWickSumB fpfBIsolatedSum
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor (wsL ++ gChunk ++ wsR)) f
      · rw [dif_pos hf, dif_pos hf]
        let gA := bRestriction (wsL ++ gChunk ++ wsR) f hf
        let gC := castFpf (congrArg bCount hword_split.symm) gA
        -- Check: `chunksPred cs ... gC ↔ ∃ hiso : bIsolated wsL gChunk wsR f, Pext (bRestrictionExt ...)`!
        -- Helper: offsets of `cs` vs `csExt`
        have hcsExt_eq : csExt = (csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest := by
          dsimp only [csExt]; rw [List.map_append, List.map_singleton, List.append_assoc]; rfl
        have hbc_ext_off_le : ∀ s : ℕ, s ≤ csL.length → chunkBOffset csExt s = s := by
          intro s hs
          rw [hcsExt_eq]; unfold chunkBOffset
          rw [List.take_append_of_le_length (by simp [hs]), ← List.map_take, List.map_map]
          have hconst : ((csL.take s).map ((fun w => 1 + bCount w) ∘ fun n => [Sum.inl n])) =
              List.replicate (csL.take s).length 1 := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_; simp [bCount_inl]
          rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, List.length_take, Nat.min_eq_left hs]
        have hoff_cs_gt : ∀ s : ℕ, csL.length < s →
            chunkBOffset cs s = chunkBOffset csExt s + bCount gChunk := by
          intro s hs1
          have hsub : s - csL.length = (s - csL.length - 1) + 1 := by omega
          have htake_cs : cs.take s = (csL.map fun n => [Sum.inl n]) ++ gChunk :: rest.take (s - csL.length - 1) := by
            dsimp only [cs]
            rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_map]
            congr 1
            conv_lhs => rw [hsub]
            rw [List.take_succ_cons]
          have htake_ext : csExt.take s = (csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest.take (s - csL.length - 1) := by
            rw [hcsExt_eq, List.take_append, List.take_of_length_le (by simp; omega), List.length_map]
            congr 1
            conv_lhs => rw [hsub]
            rw [List.take_succ_cons]
          unfold chunkBOffset
          rw [htake_cs, htake_ext, List.map_append, List.sum_append, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, bCount_inl]
          omega
        have hoff_ext_ge : ∀ s : ℕ, csL.length < s → csL.length + 1 ≤ chunkBOffset csExt s := by
          intro s hs1
          have hsub : s - csL.length = (s - csL.length - 1) + 1 := by omega
          have htake_ext : csExt.take s = (csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest.take (s - csL.length - 1) := by
            rw [hcsExt_eq, List.take_append, List.take_of_length_le (by simp; omega), List.length_map]
            congr 1
            conv_lhs => rw [hsub]
            rw [List.take_succ_cons]
          unfold chunkBOffset
          rw [htake_ext, List.map_append, List.sum_append, List.map_cons, List.sum_cons, bCount_inl]
          have hlen1 : ((csL.map fun n => [Sum.inl n]).map fun w => 1 + bCount w).sum = csL.length := by
            rw [List.map_map]
            have hc : (csL.map ((fun w => 1 + bCount w) ∘ fun n => [Sum.inl n])) = List.replicate csL.length 1 := by
              refine List.ext_getElem (by simp) fun i hi _ => ?_; simp [bCount_inl]
            rw [hc, List.sum_replicate, smul_eq_mul, mul_one]
          rw [hlen1]; omega
        have hget_cs_lt : ∀ (s : Fin cs.length), s.val < csL.length → bCount (cs.get s) = 0 := by
          intro s hs
          have heq : cs.get s = [Sum.inl (csL[s.val]'(by omega))] := by
            dsimp only [cs]
            rw [List.get_eq_getElem, List.getElem_append_left (by rw [List.length_map]; exact hs), List.getElem_map]
          rw [heq]; exact bCount_inl _
        have hget_cs_eq : ∀ (s : Fin cs.length), s.val = csL.length → cs.get s = gChunk := by
          intro s hs
          dsimp only [cs]
          rw [List.get_eq_getElem, List.getElem_append_right (by rw [List.length_map]; omega)]
          simp only [List.length_map, hs, Nat.sub_self, List.getElem_cons_zero]
        have hget_cs_gt : ∀ (s : Fin cs.length) (s' : Fin csExt.length),
            csL.length < s.val → s'.val = s.val → cs.get s = csExt.get s' := by
          intro s s' hs1 hs2
          have hlen_map : (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = csL.length := List.length_map _
          have hlt_rest : s.val - csL.length - 1 < rest.length := by
            have := s.isLt
            simp only [cs, List.length_append, List.length_map, List.length_cons] at this; omega
          have h1 : cs.get s = rest[s.val - csL.length - 1]'hlt_rest := by
            dsimp only [cs]
            rw [List.get_eq_getElem, List.getElem_append_right (by rw [hlen_map]; omega)]
            have hidx : s.val - (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = (s.val - csL.length - 1) + 1 := by
              rw [hlen_map]; omega
            simp only [hidx, List.getElem_cons_succ]
          have h2 : csExt.get s' = rest[s.val - csL.length - 1]'hlt_rest := by
            rw [List.get_eq_getElem]
            have h3 : csExt[s'.val]'s'.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s'.val]'(by rw [← hcsExt_eq]; exact s'.isLt) := by
              congr 1
            rw [h3, List.getElem_append_right (by rw [hlen_map]; omega)]
            have hidx : s'.val - (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = (s.val - csL.length - 1) + 1 := by
              rw [hlen_map, hs2]; omega
            simp only [hidx, List.getElem_cons_succ]
          exact h1.trans h2.symm
        have hget_ext_le : ∀ (s : Fin csExt.length), s.val ≤ csL.length → bCount (csExt.get s) = 0 := by
          intro s hs
          have hlen_map : (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = csL.length := List.length_map _
          rcases lt_or_eq_of_le hs with hlt | heq
          · have h1 : csExt.get s = [Sum.inl (csL[s.val]'(by omega))] := by
              rw [List.get_eq_getElem]
              have h3 : csExt[s.val]'s.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s.val]'(by rw [← hcsExt_eq]; exact s.isLt) := by congr 1
              rw [h3, List.getElem_append_left (by rw [hlen_map]; exact hlt), List.getElem_map]
            rw [h1]; exact bCount_inl _
          · have h1 : csExt.get s = [Sum.inl 0] := by
              rw [List.get_eq_getElem]
              have h3 : csExt[s.val]'s.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s.val]'(by rw [← hcsExt_eq]; exact s.isLt) := by congr 1
              rw [h3, List.getElem_append_right (by rw [hlen_map]; omega)]
              simp only [hlen_map, heq, Nat.sub_self, List.getElem_cons_zero]
            rw [h1]; exact bCount_inl _
        have hbcLR : bCount (wsL ++ wsR) = bCount wsL + bCount wsR := bCount_append wsL wsR
        have hbcA : bCount (wsL ++ gChunk ++ wsR) = bCount wsL + bCount gChunk + bCount wsR := by
          rw [bCount_append, bCount_append]
        let extBIdx : Fin (bCount (wsL ++ wsR)) → Fin (bCount (wsL ++ gChunk ++ wsR)) := fun i =>
          if hi : i.val < bCount wsL then ⟨i.val, by omega⟩ else ⟨i.val + bCount gChunk, by omega⟩
        have hext_inj : Function.Injective extBIdx := by
          intro a b h
          have hv := congrArg Fin.val h
          dsimp only [extBIdx] at hv
          split_ifs at hv with ha hb hb <;> (dsimp only at hv; exact Fin.ext (by omega))
        -- Key equivalence: `chunksPred cs ... gC ↔ ∃ hiso : bIsolated wsL gChunk wsR f, Pext (bRestrictionExt ...)`!
        have hiff_main : chunksPred cs (fun hOut => P (castFpf (by simp [cs]) hOut)) gC ↔
            ∃ hiso : bIsolated wsL gChunk wsR f, Pext (bRestrictionExt wsL gChunk wsR f hf hiso) := by
          have hiso_iff : bIsolated wsL gChunk wsR f ↔
              ∀ b : Fin (bCount (wsL ++ gChunk ++ wsR)),
                csL.length < b.val → b.val < csL.length + 1 + bCount gChunk →
                csL.length < (gA.val b).val ∧ (gA.val b).val < csL.length + 1 + bCount gChunk := by
            dsimp only [gA]
            rw [bIsolated_iff_bRestriction_interval wsL gChunk wsR f hf, hbc_wsL]
            exact ⟨fun h b h1 h2 => ⟨by have := (h b (by omega) h2).1; omega, (h b (by omega) h2).2⟩,
                   fun h b h1 h2 => ⟨by have := (h b (by omega) h2).1; omega, (h b (by omega) h2).2⟩⟩
          -- Helper: for any `hiso : bIsolated wsL gChunk wsR f`, the outer `B`-restrictions of `gC` and `gExt` agree!
          have houter_match : ∀ (hiso : bIsolated wsL gChunk wsR f)
              (hisoC : chunksBIsolated cs gC)
              (hisoE : chunksBIsolated csExt (castFpf hbc_ext (bRestrictionExt wsL gChunk wsR f hf hiso))),
              castFpf (by simp [cs]) (chunkOuterRestriction cs gC hisoC) =
                castFpf hlen_ext (chunkOuterRestriction csExt (castFpf hbc_ext (bRestrictionExt wsL gChunk wsR f hf hiso)) hisoE) := by
            intro hiso hisoC hisoE
            let gE := castFpf hbc_ext (bRestrictionExt wsL gChunk wsR f hf hiso)
            -- Show `(chunkOuterBEmb cs s).val = (extBIdx ((chunkOuterBEmb csExt s').cast hbc_ext.symm)).val`
            have hemb_rel : ∀ (k : Fin (csL.length + (gChunk :: rest).length)),
                (chunkOuterBEmb cs (k.cast (by simp [cs]))).val =
                  (extBIdx ((chunkOuterBEmb csExt (k.cast hlen_ext.symm)).cast hbc_ext.symm)).val := by
              intro k
              change chunkBOffset cs k.val = (extBIdx ⟨chunkBOffset csExt k.val, _⟩).val
              dsimp only [extBIdx]
              by_cases hk : k.val ≤ csL.length
              · rw [dif_pos (by change chunkBOffset csExt k.val < bCount wsL; rw [hbc_ext_off_le k.val hk, hbc_wsL]; omega)]
                dsimp only
                rw [hbc_csL_off k.val hk, hbc_ext_off_le k.val hk]
              · have hgt : csL.length < k.val := lt_of_not_ge hk
                rw [dif_neg (by change ¬ chunkBOffset csExt k.val < bCount wsL; have := hoff_ext_ge k.val hgt; rw [hbc_wsL]; omega)]
                dsimp only
                rw [hoff_cs_gt k.val hgt]
            apply Subtype.ext; funext k
            have h1 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction cs gC hisoC (k.cast (by simp [cs])))
            have h2 := congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction csExt gE hisoE (k.cast hlen_ext.symm))
            have h3 := congrArg Fin.val (extBIdx_bRestrictionExt wsL gChunk wsR f hf hiso
              ((chunkOuterBEmb csExt (k.cast hlen_ext.symm)).cast hbc_ext.symm))
            -- Compare `gA.val (extBIdx ...)` with `gC.val (chunkOuterBEmb cs ...)`
            have hidx_eq : extBIdx ((chunkOuterBEmb csExt (k.cast hlen_ext.symm)).cast hbc_ext.symm) =
                (chunkOuterBEmb cs (k.cast (by simp [cs]))).cast (by rw [hword_split]) :=
              Fin.ext (hemb_rel k).symm
            have hval_g : (gC.val (chunkOuterBEmb cs (k.cast (by simp [cs])))).val =
                (gA.val (extBIdx ((chunkOuterBEmb csExt (k.cast hlen_ext.symm)).cast hbc_ext.symm))).val := by
              simp only [gC, castFpf_apply, Fin.val_cast]
              exact congrArg (fun x => (gA.val x).val) hidx_eq.symm
            have hval_e : ((bRestrictionExt wsL gChunk wsR f hf hiso).val
                ((chunkOuterBEmb csExt (k.cast hlen_ext.symm)).cast hbc_ext.symm)) =
                (chunkOuterBEmb csExt ((chunkOuterRestriction csExt gE hisoE).val (k.cast hlen_ext.symm))).cast hbc_ext.symm := by
              apply Fin.ext; simpa [gE, castFpf_apply] using h2.symm
            rw [hval_e] at h3
            have hrel_out := hemb_rel (((chunkOuterRestriction csExt gE hisoE).val (k.cast hlen_ext.symm)).cast hlen_ext)
            simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hrel_out
            -- Now `(chunkOuterBEmb cs (lhs)).val = (chunkOuterBEmb cs (rhs)).val`!
            have heq_emb : chunkOuterBEmb cs ((chunkOuterRestriction cs gC hisoC).val (k.cast (by simp [cs]))) =
                chunkOuterBEmb cs ((((chunkOuterRestriction csExt gE hisoE).val (k.cast hlen_ext.symm)).cast hlen_ext).cast (by simp [cs])) := by
              apply Fin.ext
              rw [h1, hval_g, ← h3, ← hrel_out]
              simp only [Fin.cast_cast]
            have hinj := (chunkOuterBEmb cs).injective heq_emb
            exact Fin.ext (by simpa [castFpf_apply] using congrArg Fin.val hinj)
          constructor
          · rintro ⟨hisoC, hP⟩
            have hiso : bIsolated wsL gChunk wsR f := by
              rw [hiso_iff]
              intro b hb1 hb2
              let sM : Fin cs.length := ⟨csL.length, by simp [cs]⟩
              have h1 := hisoC sM (b.cast (by rw [hword_split])) (by
                change chunkBOffset cs csL.length < b.val
                rw [hbc_csL_off _ le_rfl]; exact hb1) (by
                change b.val < chunkBOffset cs csL.length + 1 + bCount (cs.get sM)
                rw [hbc_csL_off _ le_rfl, hget_cs_eq sM rfl]; exact hb2)
              rw [hbc_csL_off _ le_rfl, hget_cs_eq sM rfl] at h1
              simpa [gC, castFpf_apply] using h1
            refine ⟨hiso, ?_⟩
            let gE := castFpf hbc_ext (bRestrictionExt wsL gChunk wsR f hf hiso)
            have hisoE : chunksBIsolated csExt gE := by
              intro s b hb1 hb2
              by_cases hs : s.val ≤ csL.length
              · rw [hget_ext_le s hs] at hb2; omega
              · have hgt : csL.length < s.val := lt_of_not_ge hs
                have hb_ge : bCount wsL ≤ b.val := by
                  have := hoff_ext_ge s.val hgt; omega
                let sC : Fin cs.length := ⟨s.val, by have := s.isLt; simp [cs, csExt] at this ⊢; omega⟩
                have hget_eq : cs.get sC = csExt.get s := hget_cs_gt sC s hgt rfl
                have hcb_eq := hoff_cs_gt s.val hgt
                have h3 := extBIdx_bRestrictionExt wsL gChunk wsR f hf hiso (b.cast hbc_ext.symm)
                have h3b : (extBIdx (b.cast hbc_ext.symm)).val = b.val + bCount gChunk := by
                  dsimp only [extBIdx]; rw [dif_neg (by simpa using (not_lt.mpr hb_ge))]; rfl
                have hC_step := hisoC sC ((extBIdx (b.cast hbc_ext.symm)).cast (by rw [hword_split])) (by
                  change chunkBOffset cs s.val < (extBIdx (b.cast hbc_ext.symm)).val
                  rw [hcb_eq, h3b]; omega) (by
                  change (extBIdx (b.cast hbc_ext.symm)).val < chunkBOffset cs s.val + 1 + bCount (cs.get sC)
                  rw [hcb_eq, h3b, hget_eq]; omega)
                rw [hcb_eq, hget_eq] at hC_step
                have hgval : (gC.val ((extBIdx (b.cast hbc_ext.symm)).cast (by rw [hword_split]))).val =
                    (extBIdx ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm))).val := by
                  simp only [gC, gA, castFpf_apply, Fin.val_cast, Fin.cast_cast, Fin.cast_refl]
                  exact (congrArg Fin.val h3).symm
                rw [hgval] at hC_step
                have hge_out : bCount wsL ≤ ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm)).val := by
                  by_contra hlt_out
                  have hv : (extBIdx ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm))).val =
                      ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm)).val := by
                    dsimp only [extBIdx]; rw [dif_pos (lt_of_not_ge hlt_out)]
                  rw [hv] at hC_step
                  have := hoff_ext_ge s.val hgt; omega
                have hv : (extBIdx ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm))).val =
                    ((bRestrictionExt wsL gChunk wsR f hf hiso).val (b.cast hbc_ext.symm)).val + bCount gChunk := by
                  dsimp only [extBIdx]; rw [dif_neg (not_lt.mpr hge_out)]
                rw [hv] at hC_step
                simp only [gE, castFpf_apply, Fin.val_cast]
                omega
            refine ⟨hisoE, ?_⟩
            dsimp only
            rw [← houter_match hiso hisoC hisoE]; exact hP
          · rintro ⟨hiso, hisoE, hP⟩
            let gE := castFpf hbc_ext (bRestrictionExt wsL gChunk wsR f hf hiso)
            have hisoC : chunksBIsolated cs gC := by
              intro s b hb1 hb2
              by_cases hs1 : s.val < csL.length
              · rw [hget_cs_lt s hs1] at hb2; omega
              · by_cases hs2 : s.val = csL.length
                · rw [hget_cs_eq s hs2] at hb2 ⊢
                  rw [hbc_csL_off s.val (by omega)] at hb1 hb2 ⊢
                  have h1 := (hiso_iff.mp hiso) (b.cast (by rw [hword_split])) (by simpa [hs2] using hb1)
                    (by simpa [hs2] using hb2)
                  simpa [gC, castFpf_apply, hs2] using h1
                · have hgt : csL.length < s.val := by omega
                  let sE : Fin csExt.length := ⟨s.val, by have := s.isLt; simp [cs, csExt] at this ⊢; omega⟩
                  have hget_eq : cs.get s = csExt.get sE := hget_cs_gt s sE hgt rfl
                  have hcb_eq := hoff_cs_gt s.val hgt
                  have hge_mid : bCount wsL + bCount gChunk ≤ b.val := by
                    have := hoff_ext_ge s.val hgt; rw [hcb_eq] at hb1; omega
                  let bE : Fin (bCount (chunkWord csExt)) := ⟨b.val - bCount gChunk, by
                    have := b.isLt
                    have hbc_rel : bCount (chunkWord cs) = bCount (chunkWord csExt) + bCount gChunk := by
                      rw [hword_split, hbcA, ← hbc_ext, hbcLR]; omega
                    omega⟩
                  have hext_bE : extBIdx (bE.cast hbc_ext.symm) = b.cast (by rw [hword_split]) := by
                    apply Fin.ext
                    simp only [extBIdx, bE, Fin.val_cast]
                    rw [dif_neg (by omega)]
                    dsimp only; omega
                  have hE_step := hisoE sE bE (by
                    change chunkBOffset csExt s.val < bE.val
                    rw [hcb_eq] at hb1; dsimp only [bE]; omega) (by
                    change bE.val < chunkBOffset csExt s.val + 1 + bCount (csExt.get sE)
                    rw [hcb_eq, hget_eq] at hb2; dsimp only [bE]; omega)
                  simp only [castFpf_apply, Fin.val_cast] at hE_step
                  dsimp only [sE] at hE_step
                  have h3 : extBIdx ((bRestrictionExt wsL gChunk wsR f hf hiso).val (bE.cast hbc_ext.symm)) =
                      gA.val (extBIdx (bE.cast hbc_ext.symm)) :=
                    extBIdx_bRestrictionExt wsL gChunk wsR f hf hiso (bE.cast hbc_ext.symm)
                  rw [hext_bE] at h3
                  have hge_out : bCount wsL ≤ ((bRestrictionExt wsL gChunk wsR f hf hiso).val (bE.cast hbc_ext.symm)).val := by
                    have := hoff_ext_ge s.val hgt; omega
                  have hv : (extBIdx ((bRestrictionExt wsL gChunk wsR f hf hiso).val (bE.cast hbc_ext.symm))).val =
                      ((bRestrictionExt wsL gChunk wsR f hf hiso).val (bE.cast hbc_ext.symm)).val + bCount gChunk := by
                    dsimp only [extBIdx]; rw [dif_neg (not_lt.mpr hge_out)]
                  have hgv : (gC.val b).val = ((bRestrictionExt wsL gChunk wsR f hf hiso).val (bE.cast hbc_ext.symm)).val + bCount gChunk := by
                    simp only [gC, castFpf_apply, Fin.val_cast]
                    have := congrArg Fin.val h3
                    rw [hv] at this; exact this.symm
                  rw [hgv, hcb_eq, hget_eq]; dsimp only [sE]; omega
            refine ⟨hisoC, ?_⟩
            dsimp only
            rw [houter_match hiso hisoC hisoE]; exact hP
        by_cases h1 : noIntraMixed (wsL ++ gChunk ++ wsR) f ∧
            chunksPred cs (fun hOut => P (castFpf (by simp [cs]) hOut)) gC
        · obtain ⟨hni, hcp⟩ := h1
          obtain ⟨hiso, hPe⟩ := hiff_main.mp hcp
          rw [if_pos ⟨hni, hcp⟩, dif_pos hiso, if_pos ⟨hni, hPe⟩]
        · rw [if_neg h1]
          by_cases hiso : bIsolated wsL gChunk wsR f
          · rw [dif_pos hiso, if_neg]
            rintro ⟨hni, hPe⟩
            exact h1 ⟨hni, hiff_main.mpr ⟨hiso, hPe⟩⟩
          · rw [dif_neg hiso]
      · rw [dif_neg hf, dif_neg hf]
    -- Step 2: Apply `fpfBIsolatedSum_eq_sum_openLeg` and then the IH on `rest`!
    rw [hstep1, fpfBIsolatedSum_eq_sum_openLeg]
    -- For each `m`, identify `wsL ++ Sum.inl m :: wsR` with `chunkWord (((csL ++ [m]).map [inl]) ++ rest)`!
    have hstep_m : ∀ m : ℕ,
        fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR) (fun g => Pext (castFpf (bCount_append_inl wsL wsR m) g)) =
          fpfMixedWickSumB q (chunkWord (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest))
            (chunksPred (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest)
              (fun hOut => P (castFpf (by simp) hOut))) := by
      intro m
      let csM := ((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest
      have hwm : wsL ++ Sum.inl m :: wsR = chunkWord csM := by
        dsimp only [wsL, wsR, csM]
        rw [chunkWord_append, chunkWord_map_inl]
        have hba : baList (csL ++ [m]) = baList csL ++ [Sum.inr (), Sum.inl m] := by
          simp [baList]
        rw [hba]; simp only [List.append_assoc, List.cons_append, List.nil_append]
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
      refine haux hwm _ _ fun g => ?_
      have hlen_eq : csExt.length = csM.length := by simp [csExt, csM]
      have hbc_get : ∀ s : Fin csExt.length, bCount (csExt.get s) = bCount (csM.get (s.cast hlen_eq)) := by
        intro s
        have hcsExt_eq : csExt = (csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest := by
          dsimp only [csExt]; rw [List.map_append, List.map_singleton, List.append_assoc]; rfl
        have hcsM_eq : csM = (csL.map fun n => [Sum.inl n]) ++ [Sum.inl m] :: rest := by
          dsimp only [csM]; rw [List.map_append, List.map_singleton, List.append_assoc]; rfl
        by_cases h1 : s.val < csL.length
        · have e1 : csExt.get s = [Sum.inl (csL[s.val]'(by omega))] := by
            rw [List.get_eq_getElem]
            have h3 : csExt[s.val]'s.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s.val]'(by rw [← hcsExt_eq]; exact s.isLt) := by congr 1
            rw [h3, List.getElem_append_left (by simp only [List.length_map]; exact h1), List.getElem_map]
          have e2 : csM.get (s.cast hlen_eq) = [Sum.inl (csL[s.val]'(by omega))] := by
            rw [List.get_eq_getElem]
            have h3 : csM[s.val]'(by omega) = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl m] :: rest)[s.val]'(by rw [← hcsM_eq]; omega) := by congr 1
            simpa only [Fin.val_cast] using (h3.trans (by rw [List.getElem_append_left (by simp only [List.length_map]; exact h1), List.getElem_map]))
          rw [e1, e2]
        · by_cases h2 : s.val = csL.length
          · have e1 : csExt.get s = [Sum.inl 0] := by
              rw [List.get_eq_getElem]
              have h3 : csExt[s.val]'s.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s.val]'(by rw [← hcsExt_eq]; exact s.isLt) := by congr 1
              rw [h3, List.getElem_append_right (by simp only [List.length_map]; omega)]
              simp only [List.length_map, h2, Nat.sub_self, List.getElem_cons_zero]
            have e2 : csM.get (s.cast hlen_eq) = [Sum.inl m] := by
              rw [List.get_eq_getElem]
              have h3 : csM[s.val]'(by omega) = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl m] :: rest)[s.val]'(by rw [← hcsM_eq]; omega) := by congr 1
              simpa only [Fin.val_cast] using (h3.trans (by
                rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
                simp only [List.length_map, h2, Nat.sub_self, List.getElem_cons_zero]))
            rw [e1, e2, bCount_inl, bCount_inl]
          · have hgt : csL.length < s.val := by omega
            have hlen_map : (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = csL.length := List.length_map _
            have hidx : s.val - (csL.map fun n : ℕ => ([Sum.inl n] : List (ℕ ⊕ Unit))).length = (s.val - csL.length - 1) + 1 := by
              rw [hlen_map]; omega
            have hlt_rest : s.val - csL.length - 1 < rest.length := by
              have hlen_c : csExt.length = csL.length + 1 + rest.length := by
                rw [hcsExt_eq, List.length_append, List.length_map, List.length_cons]; omega
              have := s.isLt; omega
            have e1 : csExt.get s = rest[s.val - csL.length - 1]'hlt_rest := by
              rw [List.get_eq_getElem]
              have h3 : csExt[s.val]'s.isLt = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl 0] :: rest)[s.val]'(by rw [← hcsExt_eq]; exact s.isLt) := by congr 1
              rw [h3, List.getElem_append_right (by rw [hlen_map]; omega)]
              simp only [hidx, List.getElem_cons_succ]
            have e2 : csM.get (s.cast hlen_eq) = rest[s.val - csL.length - 1]'hlt_rest := by
              rw [List.get_eq_getElem]
              have h3 : csM[s.val]'(by omega) = ((csL.map fun n => [Sum.inl n]) ++ [Sum.inl m] :: rest)[s.val]'(by rw [← hcsM_eq]; omega) := by congr 1
              simpa only [Fin.val_cast] using (h3.trans (by
                rw [List.getElem_append_right (by rw [hlen_map]; omega)]
                simp only [hidx, List.getElem_cons_succ]))
            rw [e1, e2]
      have hoff_eq : ∀ s : ℕ, chunkBOffset csExt s = chunkBOffset csM s := by
        intro s; unfold chunkBOffset
        have hmap : (csExt.take s).map (fun w => 1 + bCount w) = (csM.take s).map (fun w => 1 + bCount w) := by
          refine List.ext_getElem (by simp [hlen_eq]) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_take]
          have hi_lt : i < csExt.length := by simp at hi1; omega
          have h := hbc_get ⟨i, hi_lt⟩
          simp only [List.get_eq_getElem, Fin.val_cast] at h
          rw [h]
        rw [hmap]
      have hbc_eq_m : bCount (chunkWord csExt) = bCount (chunkWord csM) := by
        rw [bCount_chunkWord, bCount_chunkWord]
        have hmap : csExt.map (fun w => 1 + bCount w) = csM.map (fun w => 1 + bCount w) := by
          refine List.ext_getElem (by simp [hlen_eq]) fun i hi1 hi2 => ?_
          simp only [List.getElem_map]
          have hi_lt : i < csExt.length := by simp at hi1; omega
          have h := hbc_get ⟨i, hi_lt⟩
          simp only [List.get_eq_getElem, Fin.val_cast] at h
          rw [h]
        rw [hmap]
      have hcast_g : castFpf (by rw [hwm]) g = castFpf hbc_eq_m (castFpf hbc_ext (castFpf (bCount_append_inl wsL wsR m) g)) := by
        apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
      rw [hcast_g]
      let gE := castFpf hbc_ext (castFpf (bCount_append_inl wsL wsR m) g)
      change chunksPred csExt (fun hOut => P (castFpf hlen_ext hOut)) gE ↔
        chunksPred csM (fun hOut => P (castFpf (by simp [csM]) hOut)) (castFpf hbc_eq_m gE)
      have hiso_iff_m : chunksBIsolated csExt gE ↔ chunksBIsolated csM (castFpf hbc_eq_m gE) := by
        constructor
        · intro h s b hb1 hb2
          have h1 := h (s.cast hlen_eq.symm) (b.cast hbc_eq_m.symm)
            (by rw [hoff_eq]; exact hb1)
            (by rw [hoff_eq, hbc_get (s.cast hlen_eq.symm)]; simpa using hb2)
          rw [hoff_eq, hbc_get (s.cast hlen_eq.symm)] at h1
          simpa [castFpf_apply] using h1
        · intro h s b hb1 hb2
          have h1 := h (s.cast hlen_eq) (b.cast hbc_eq_m)
            (by rw [← hoff_eq]; exact hb1)
            (by rw [← hoff_eq, ← hbc_get s]; exact hb2)
          rw [← hoff_eq, ← hbc_get s] at h1
          simpa [castFpf_apply] using h1
      have hrest_eq_m : ∀ (hE : chunksBIsolated csExt gE) (hM : chunksBIsolated csM (castFpf hbc_eq_m gE)),
          castFpf hlen_ext (chunkOuterRestriction csExt gE hE) =
            castFpf (by simp [csM]) (chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM) := by
        intro hE hM
        apply Subtype.ext; funext k
        have h1 : chunkBOffset csExt ((chunkOuterRestriction csExt gE hE).val (k.cast hlen_ext.symm)).val =
            (gE.val (chunkOuterBEmb csExt (k.cast hlen_ext.symm))).val :=
          congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction csExt gE hE (k.cast hlen_ext.symm))
        have h2 : chunkBOffset csM ((chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM).val (k.cast (by simp [csM]))).val =
            ((castFpf hbc_eq_m gE).val (chunkOuterBEmb csM (k.cast (by simp [csM])))).val :=
          congrArg Fin.val (chunkOuterBEmb_chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM (k.cast (by simp [csM])))
        have heq_val : chunkBOffset csExt ((chunkOuterRestriction csExt gE hE).val (k.cast hlen_ext.symm)).val =
            chunkBOffset csExt ((chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM).val (k.cast (by simp [csM]))).val := by
          rw [h1, hoff_eq, h2]
          have harg : (chunkOuterBEmb csM (k.cast (by simp [csM]))).cast hbc_eq_m.symm =
              chunkOuterBEmb csExt (k.cast hlen_ext.symm) := by
            apply Fin.ext; change chunkBOffset csM k.val = chunkBOffset csExt k.val; exact (hoff_eq k.val).symm
          simp only [castFpf_apply, Fin.val_cast, harg]
        have hinj : ((chunkOuterRestriction csExt gE hE).val (k.cast hlen_ext.symm)).val =
            ((chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM).val (k.cast (by simp [csM]))).val := by
          have := (chunkOuterBEmb csExt).injective (Fin.ext (by
            change chunkBOffset csExt _ = chunkBOffset csExt _
            exact heq_val) :
            chunkOuterBEmb csExt ((chunkOuterRestriction csExt gE hE).val (k.cast hlen_ext.symm)) =
              chunkOuterBEmb csExt (((chunkOuterRestriction csM (castFpf hbc_eq_m gE) hM).val (k.cast (by simp [csM]))).cast hlen_eq.symm))
          exact congrArg Fin.val this
        exact Fin.ext (by simpa [castFpf_apply] using hinj)
      constructor
      · rintro ⟨hE, hP⟩
        refine ⟨hiso_iff_m.mp hE, ?_⟩
        dsimp only; rw [← hrest_eq_m hE (hiso_iff_m.mp hE)]; exact hP
      · rintro ⟨hM, hP⟩
        refine ⟨hiso_iff_m.mpr hM, ?_⟩
        dsimp only; rw [hrest_eq_m (hiso_iff_m.mpr hM) hM]; exact hP
    -- Now substitute `hstep_m`, apply `ih (csL ++ [m])`, and combine the double sum via `Fin.consEquiv`!
    have hP_shift : ∀ (m : ℕ),
        fpfMixedWickSumB q (wsL ++ Sum.inl m :: wsR) (fun g => Pext (castFpf (bCount_append_inl wsL wsR m) g)) =
          ∑ ns' ∈ (Fintype.piFinset fun s : Fin rest.length => Finset.range (mixedLen (rest.get s) + 1)),
            (∏ s : Fin rest.length, openLegWeight q (rest.get s) (ns' s)) *
              fpfMixedWickSumB q (baList ((csL ++ [m]) ++ List.ofFn ns'))
                (fun g => P (castFpf (by rw [bCount_baList, List.length_append, List.length_append, List.length_singleton, List.length_ofFn, List.length_cons]; omega) g)) := by
      intro m
      rw [hstep_m m]
      have hlen_m : (csL ++ [m]).length + rest.length = csL.length + (gChunk :: rest).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      let P' : FpfInvolution ((csL ++ [m]).length + rest.length) → Prop :=
        fun g => P (castFpf hlen_m g)
      have hih := ih (csL ++ [m]) P'
      dsimp only at hih
      have hlen_c1 : (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest).length = csL.length + (gChunk :: rest).length := by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega
      have hlen_c2 : (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest).length = (csL ++ [m]).length + rest.length := by
        simp only [List.length_append, List.length_map]
      have hL_eq : fpfMixedWickSumB q (chunkWord (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest))
            (chunksPred (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest) (fun hOut => P (castFpf hlen_c1 hOut))) =
          fpfMixedWickSumB q (chunkWord (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest))
            (chunksPred (((csL ++ [m]).map fun n => [Sum.inl n]) ++ rest) (fun g => P' (castFpf hlen_c2 g))) := by
        unfold fpfMixedWickSumB; refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : fpfMatches (mixedColor _) f
        · rw [dif_pos hf, dif_pos hf]
          have hcast : ∀ hOut, castFpf hlen_c1 hOut =
              castFpf hlen_m (castFpf hlen_c2 hOut) := fun hOut => by
            apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
          have hiff : chunksPred _ (fun hOut => P (castFpf hlen_c1 hOut)) (bRestriction _ f hf) ↔
              chunksPred _ (fun g => P' (castFpf hlen_c2 g)) (bRestriction _ f hf) := by
            constructor <;> rintro ⟨hiso, hP⟩ <;> refine ⟨hiso, ?_⟩
            · dsimp only [P']; rwa [← hcast]
            · dsimp only [P'] at hP; dsimp only; rwa [hcast]
          by_cases h1 : noIntraMixed _ f ∧ chunksPred _ (fun hOut => P (castFpf hlen_c1 hOut)) (bRestriction _ f hf)
          · rw [if_pos h1, if_pos ⟨h1.1, hiff.mp h1.2⟩]
          · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, hiff.mpr h2.2⟩)]
        · rw [dif_neg hf, dif_neg hf]
      rw [hL_eq, hih]
      refine Finset.sum_congr rfl fun ns' _ => ?_
      congr 1; unfold fpfMixedWickSumB
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor (baList ((csL ++ [m]) ++ List.ofFn ns'))) f
      · rw [dif_pos hf, dif_pos hf]
        have hcast_eq : castFpf (by rw [bCount_baList, List.length_append, List.length_append, List.length_singleton, List.length_ofFn, List.length_cons]; omega)
            (bRestriction (baList ((csL ++ [m]) ++ List.ofFn ns')) f hf) =
          castFpf hlen_m
            (castFpf (by rw [bCount_baList, List.length_append, List.length_ofFn])
              (bRestriction (baList ((csL ++ [m]) ++ List.ofFn ns')) f hf)) := by
          apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
        dsimp only [P']; rw [← hcast_eq]
      · rw [dif_neg hf, dif_neg hf]
    simp_rw [hP_shift, Finset.mul_sum]
    let S0 := Finset.range (mixedLen gChunk + 1)
    let Srest := Fintype.piFinset fun s : Fin rest.length => Finset.range (mixedLen (rest.get s) + 1)
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun p : ℕ × (Fin rest.length → ℕ) => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨m, ns'⟩ hp
      obtain ⟨hm, hns'⟩ := Finset.mem_product.mp hp
      refine Fintype.mem_piFinset.mpr fun s => ?_
      refine Fin.cases ?_ (fun i => ?_) s
      · simpa [S0] using hm
      · simpa [Srest] using Fintype.mem_piFinset.mp hns' i
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have htl : p₁.2 = p₂.2 := funext fun i => by simpa using congrFun h i.succ
      exact Prod.ext h0 htl
    · intro ns hns
      have hns' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hns)
      refine ⟨(ns 0, fun i => ns i.succ), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), ?_⟩
      · simpa [S0] using hns' 0
      · refine Fintype.mem_piFinset.mpr fun i => ?_
        simpa [Srest] using hns' i.succ
      · funext s; refine Fin.cases rfl (fun i => rfl) s
    · rintro ⟨m, ns'⟩ _
      dsimp only
      have hprod_cons : (∏ s : Fin (gChunk :: rest).length, openLegWeight q ((gChunk :: rest).get s) (Fin.cons (α := fun _ => ℕ) m ns' s)) =
          openLegWeight q gChunk m * ∏ s : Fin rest.length, openLegWeight q (rest.get s) (ns' s) := by
        change (∏ s : Fin (rest.length + 1), openLegWeight q ((gChunk :: rest).get s) (Fin.cons (α := fun _ => ℕ) m ns' s)) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hprod_cons, mul_assoc]
      congr 1; congr 1
      have hlist : (csL ++ [m]) ++ List.ofFn ns' = csL ++ List.ofFn (Fin.cons m ns') := by
        rw [List.ofFn_succ, List.append_assoc, List.singleton_append]
        simp only [Fin.cons_zero, Fin.cons_succ]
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
      refine haux (congrArg baList hlist) _ _ fun g => ?_
      have hlen_l : bCount (baList ((csL ++ [m]) ++ List.ofFn ns')) = csL.length + (gChunk :: rest).length := by
        rw [bCount_baList, List.length_append, List.length_append, List.length_singleton, List.length_ofFn, List.length_cons]; omega
      have hlen_r : bCount (baList (csL ++ List.ofFn (Fin.cons m ns'))) = csL.length + (gChunk :: rest).length := by
        rw [bCount_baList, List.length_append, List.length_ofFn, List.length_cons]
      have hcast_eq : castFpf hlen_l g =
          castFpf hlen_r (castFpf (by rw [congrArg baList hlist]) g) := by
        apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
      rw [hcast_eq]

open Classical in
/-- Clean wrapper for `fpfMixedWickSumB_chunks_aux` with `csL = []` and `cs = List.ofFn gs`. -/
theorem fpfMixedWickSumB_chunks_eq (q : ℝ) {r : ℕ} (gs : Fin r → List (ℕ ⊕ Unit))
    (P : FpfInvolution r → Prop) :
    let cs : List (List (ℕ ⊕ Unit)) := List.ofFn gs
    fpfMixedWickSumB q (chunkWord cs)
      (chunksPred cs (fun g => P (castFpf (List.length_ofFn (f := gs)) g))) =
    ∑ ns ∈ (Fintype.piFinset fun s : Fin r => Finset.range (mixedLen (gs s) + 1)),
      (∏ s : Fin r, openLegWeight q (gs s) (ns s)) *
        fpfMixedWickSumB q (baWord ns) (fun g => P (castFpf (bCount_baWord ns) g)) := by
  intro cs
  have hlen : cs.length = r := List.length_ofFn
  have hlen0 : ([] : List ℕ).length + cs.length = r := by rw [List.length_nil, zero_add]; exact hlen
  have hlen_cs : cs.length = ([] : List ℕ).length + cs.length := by rw [List.length_nil, zero_add]
  have haux := fpfMixedWickSumB_chunks_aux q cs [] (fun g => P (castFpf hlen0 g))
  simp only [List.map_nil, List.nil_append] at haux
  have hlhs : fpfMixedWickSumB q (chunkWord cs)
      (chunksPred cs (fun g => P (castFpf (List.length_ofFn (f := gs)) g))) =
      fpfMixedWickSumB q (chunkWord cs)
        (chunksPred cs (fun g => P (castFpf hlen0 (castFpf hlen_cs g)))) := by
    unfold fpfMixedWickSumB; refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : fpfMatches (mixedColor (chunkWord cs)) f
    · rw [dif_pos hf, dif_pos hf]
      have hcast : ∀ g : FpfInvolution cs.length,
          castFpf (List.length_ofFn (f := gs)) g =
            castFpf hlen0 (castFpf hlen_cs g) := fun g => by
        apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
      have hiff : chunksPred cs (fun g => P (castFpf (List.length_ofFn (f := gs)) g)) (bRestriction (chunkWord cs) f hf) ↔
          chunksPred cs (fun g => P (castFpf hlen0 (castFpf hlen_cs g))) (bRestriction (chunkWord cs) f hf) := by
        constructor <;> rintro ⟨hiso, hP⟩ <;> refine ⟨hiso, ?_⟩
        · dsimp only; rwa [← hcast]
        · dsimp only; rwa [hcast]
      by_cases h1 : noIntraMixed (chunkWord cs) f ∧
          chunksPred cs (fun g => P (castFpf (List.length_ofFn (f := gs)) g)) (bRestriction (chunkWord cs) f hf)
      · rw [if_pos h1, if_pos ⟨h1.1, hiff.mp h1.2⟩]
      · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, hiff.mpr h2.2⟩)]
    · rw [dif_neg hf, dif_neg hf]
  rw [hlhs, haux]
  refine Finset.sum_nbij (fun ns : Fin cs.length → ℕ => fun s : Fin r => ns (s.cast hlen.symm)) ?_ ?_ ?_ ?_
  · intro ns hns
    refine Fintype.mem_piFinset.mpr fun s => ?_
    have h1 := Fintype.mem_piFinset.mp hns (s.cast hlen.symm)
    simpa [cs] using h1
  · intro ns₁ _ ns₂ _ h
    funext s; have := congrFun h (s.cast hlen); simpa using this
  · intro ns hns
    refine ⟨fun s => ns (s.cast hlen), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun s => ?_), ?_⟩
    · have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hns) (s.cast hlen)
      simpa [cs] using h1
    · funext s; simp
  · intro ns _
    have hprod : (∏ s : Fin cs.length, openLegWeight q (cs.get s) (ns s)) =
        ∏ s : Fin r, openLegWeight q (gs s) (ns (s.cast hlen.symm)) := by
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun s => ?_
      simp only [cs, List.get_eq_getElem, List.getElem_ofFn, finCongr_apply, Fin.cast_cast, Fin.cast_refl]; rfl
    rw [hprod]
    congr 1
    have hlist : baList (List.ofFn ns) = baWord (fun s : Fin r => ns (s.cast hlen.symm)) := by
      rw [baList_ofFn]; unfold baWord
      congr 1; refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp
    have haux_eq : ∀ {w₁ w₂ : List (ℕ ⊕ Unit)} (hw : w₁ = w₂)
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
    refine haux_eq hlist _ _ fun g => ?_
    have hcast_eq : castFpf hlen0 (castFpf (by rw [bCount_baList, List.length_ofFn, List.length_nil, zero_add]) g) =
        castFpf (bCount_baWord (fun s : Fin r => ns (s.cast hlen.symm))) (castFpf (by rw [hlist]) g) := by
      apply Subtype.ext; funext x; apply Fin.ext; simp only [castFpf_apply, Fin.val_cast, Fin.cast_cast]
    rw [hcast_eq]

end BaWordContraction

end SixBirdsBH.Replica.Gravitational.WallChart
