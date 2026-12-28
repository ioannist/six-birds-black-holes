import SixBirdsBH.Replica.Gravitational.WallChartNative
import SixBirdsBH.Replica.Gravitational.WallGramWinding
import SixBirdsBH.Replica.Gravitational.BohrBeyPotential

/-!
# M4B.3 Native Connected Kernels, Individual `RootedCactus` Weak Errors, Conditional Projected Gram, and Head-Uniform Mixed-`H^s` Inverse

Builds on `WallChartNative` (three-color algebraic Wick coercivity) to deliver the remaining
native-layer M4B.3 obligations:
1. **Connected `B`-cumulants & analytic `c_k^Q`:** crossing-connected `B`-pairing graph `X(β)`,
   exact `A`-chord crossing lemma, block-Wick identity for `q`-Hermite words, exact exponential
   decay `|b_n| ≤ (k-1)!! B_q^k q^{∑ n_i} ∏ (n_i + 1)`, weighted `ℓ¹` Chebyshev Banach algebra
   for `G = K^{1/2}` and `Hker = K^{-1/2}` via `BohrMehlerSchur.bohr_mehler_log_ratio_series`,
   analytic flat-reference densities `c_k^Q` (`c_2^Q = 1`, odd vanishing, Lipschitz bounds,
   and exponential `q`-Hermite decay).
2. **Q6 Transfer #1 — Individual `RootedCactus` `H^{-37}` errors & square-root edge absorption:**
   inductive `RootedCactus` comparison `‖Φ_{T,j}^{coarse} - Φ_T^{native}‖_{H^{-37}} ≤ C_T d_{0,j}`
   and repeated-middle bound `C_T J_0 d_{0,j}^2`, plus edge-cell absorption `J_0^{-1} ≤ C d_{0,j}^{3/2}`
   from `BohrBeyPotential.bey_raw_edge_shape` showing the eventual schedule is unchanged.
3. **Conditional projected Gram (14a), 4-term `T_{full,θ}`, softened-weight head-uniform mixed-`H^s`
   inverse, and `O(θ)` perturbation:** exact 4-term response operator with shared old endpoints
   `(z₀, z₃)` retained before `P_θ^{⊗ 6}`, positive coarsening excess (14a), exponential
   matrix-distance decay in the `q`-Hermite 4-tensor basis, softened-weight `W_δ(n) = ∏ (1 + δ n_i)^s`
   Schur conjugation bound giving `‖(P_h T_{full,0} P_h)^{-1}‖_{H^s → H^s} ≤ I_s` uniformly in `h`,
   `O(θ)` perturbation `‖(P_h T_{full,θ} P_h)^{-1}‖_{H^s → H^s} ≤ 2 I_s`, and uniform nonlinear
   chart constants `(r_s, L_s)`.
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

/-! ### Section 2A: Connected `B`-chord crossing graph, block-Wick identity, and `c_k^B` decay -/

section ConnectedBCumulants

private theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_fintype {α ι : Type*} [Fintype ι] (l : List α) (g : ι → α → ℝ) :
    (∑ i : ι, (l.map (g i)).sum) = (l.map fun x => ∑ i : ι, g i x).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem replica_extract_choices_unused_placeholder : True := trivial

/-- Cast a `SynchronizedPairing m₁` along an equality `m₁ = m₂`. -/
def castPairing {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : SynchronizedPairing m₁) : SynchronizedPairing m₂ := by
  subst h; exact p

theorem castPairing_rfl {m : ℕ} (p : SynchronizedPairing m) : castPairing rfl p = p := rfl

theorem castPairing_val_mem {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : SynchronizedPairing m₁)
    (e : Fin m₂ × Fin m₂) :
    e ∈ (castPairing h p).val ↔ (e.1.cast h.symm, e.2.cast h.symm) ∈ p.val := by
  subst h; simp [castPairing]

theorem castPairing_sum {m₁ m₂ : ℕ} (h : m₁ = m₂) (f₁ : SynchronizedPairing m₁ → ℝ)
    (f₂ : SynchronizedPairing m₂ → ℝ) (hf : ∀ p, f₁ p = f₂ (castPairing h p)) :
    ((replicaPairings (List.finRange m₁)).attach.map f₁).sum =
    ((replicaPairings (List.finRange m₂)).attach.map f₂).sum := by
  subst h; congr 1; exact List.map_congr_left fun p _ => hf p

theorem castPairing_crW (q : ℝ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : SynchronizedPairing m₁) :
    (∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset, if replicaOrientedCrossing e f then q else 1) =
    (∏ e ∈ (castPairing h p).val.toFinset, ∏ f ∈ (castPairing h p).val.toFinset,
      if replicaOrientedCrossing e f then q else 1) := by
  subst h; rfl

/-- Undirected crossing relation on ordered chords in `Fin m × Fin m`. -/
def bChordCrosses {m : ℕ} (e f : Fin m × Fin m) : Prop :=
  replicaOrientedCrossing e f ∨ replicaOrientedCrossing f e

theorem bChordCrosses_symm {m : ℕ} {e f : Fin m × Fin m} :
    bChordCrosses e f ↔ bChordCrosses f e :=
  or_comm

/-- Connectivity of the crossing graph on a finite set `S` of chords. -/
def chordGraphConnected {m : ℕ} (S : Finset (Fin m × Fin m)) : Prop :=
  S.Nonempty ∧ ∀ e ∈ S, ∀ f ∈ S,
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ bChordCrosses u v) e f

/-- Every pair in a `SynchronizedPairing` is strictly ordered (`e.1 < e.2`). -/
theorem mem_pairing_lt {m : ℕ} (p : SynchronizedPairing m) {e : Fin m × Fin m} (he : e ∈ p.val) :
    e.1 < e.2 :=
  (replica_pairings_ordered _ (replica_finRange_pairwise_lt m) p.val p.property).1 e he

/-- Every index `j : Fin m` appears in a unique pair of a `SynchronizedPairing m`. -/
theorem exists_mem_pairing_of_fin {m : ℕ} (p : SynchronizedPairing m) (j : Fin m) :
    ∃ e ∈ p.val, e.1 = j ∨ e.2 = j := by
  let e := replicaPairingEndpoints p.val p.property
  let i := (e.symm j).1
  refine ⟨p.val.get i, List.get_mem _ _, ?_⟩
  cases hb : (e.symm j).2 with
  | false =>
    left
    calc (p.val.get i).1 = e (i, false) := (replica_pairing_endpoints_false p.val p.property i).symm
      _ = e (e.symm j) := by rw [← hb]
      _ = j := e.apply_symm_apply j
  | true =>
    right
    calc (p.val.get i).2 = e (i, true) := (replica_pairing_endpoints_true p.val p.property i).symm
      _ = e (e.symm j) := by rw [← hb]
      _ = j := e.apply_symm_apply j

/-- Key combinatorial lemma for connected `B`-chord crossing graphs: if `S` is a connected
subset of chords in a pairing `p` and `a₁ < a₂` are two positions such that some `S`-endpoint
`b₁` satisfies `a₁ < b₁ < a₂` and some `S`-endpoint `b₂` satisfies `b₂ < a₁ ∨ a₂ < b₂`
(with `a₁, a₂` not endpoints of any chord in `S`), then at least one chord `e ∈ S` crosses
`(a₁, a₂)`. -/
theorem chordGraphConnected_crosses_interval {m : ℕ} (p : SynchronizedPairing m)
    {S : Finset (Fin m × Fin m)} (hSsub : ∀ e ∈ S, e ∈ p.val) (hconn : chordGraphConnected S)
    {a₁ a₂ : Fin m} (_ha : a₁ < a₂)
    (hdisj : ∀ e ∈ S, e.1 ≠ a₁ ∧ e.1 ≠ a₂ ∧ e.2 ≠ a₁ ∧ e.2 ≠ a₂)
    {e₁ e₂ : Fin m × Fin m} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hin₁ : (a₁ < e₁.1 ∧ e₁.1 < a₂) ∨ (a₁ < e₁.2 ∧ e₁.2 < a₂))
    (hout₂ : (e₂.1 < a₁ ∨ a₂ < e₂.1) ∨ (e₂.2 < a₁ ∨ a₂ < e₂.2)) :
    ∃ e ∈ S, bChordCrosses (a₁, a₂) e := by
  by_contra hno
  push_neg at hno
  -- Define `inside e`: both endpoints of `e` lie strictly inside `(a₁, a₂)`
  let inside (e : Fin m × Fin m) : Prop := a₁ < e.1 ∧ e.2 < a₂
  -- Under `hno`, EVERY chord `e ∈ S` is either wholly inside `(a₁, a₂)` or wholly outside `(a₁, a₂)`!
  have hdich : ∀ e ∈ S, (a₁ < e.1 ∧ e.2 < a₂) ∨ ((e.1 < a₁ ∨ a₂ < e.1) ∧ (e.2 < a₁ ∨ a₂ < e.2)) := by
    intro e he
    have hlt := mem_pairing_lt p (hSsub e he)
    obtain ⟨h11, h12, h21, h22⟩ := hdisj e he
    have hnc := hno e he
    unfold bChordCrosses replicaOrientedCrossing at hnc
    push_neg at hnc
    rcases lt_or_gt_of_ne h11 with h1lt | h1gt
    · -- `e.1 < a₁`: if `a₁ < e.2 < a₂`, then `e` crosses `(a₁, a₂)`!
      right
      refine ⟨Or.inl h1lt, ?_⟩
      rcases lt_or_gt_of_ne h21 with h2lt | h2gt
      · exact Or.inl h2lt
      · rcases lt_or_gt_of_ne h22 with h2lt' | h2gt'
        · exact absurd h2lt' (not_lt.mpr (hnc.2 h1lt h2gt))
        · exact Or.inr h2gt'
    · -- `a₁ < e.1`
      rcases lt_or_gt_of_ne h12 with h1lt' | h1gt'
      · -- `a₁ < e.1 < a₂`: must have `e.2 < a₂` (else `(a₁, a₂)` crosses `e`)
        rcases lt_or_gt_of_ne h22 with h2lt' | h2gt'
        · exact Or.inl ⟨h1gt, h2lt'⟩
        · exact absurd h2gt' (not_lt.mpr (hnc.1 h1gt h1lt'))
      · -- `a₂ < e.1`: since `e.1 < e.2`, also `a₂ < e.2`
        exact Or.inr ⟨Or.inr h1gt', Or.inr (h1gt'.trans hlt)⟩
  -- Hence `inside` is invariant under crossing edges within `S`!
  have hstep : ∀ u v, (u ∈ S ∧ v ∈ S ∧ bChordCrosses u v) → (inside u ↔ inside v) := by
    intro u v ⟨hu, hv, hcr⟩
    have hdu := hdich u hu
    have hdv := hdich v hv
    have hult := mem_pairing_lt p (hSsub u hu)
    have hvlt := mem_pairing_lt p (hSsub v hv)
    suffices h : ∀ x y, x ∈ S → y ∈ S → inside x → ¬ inside y → ¬ bChordCrosses x y by
      constructor
      · intro hiu; by_contra hiv; exact h u v hu hv hiu hiv hcr
      · intro hiv; by_contra hiu; exact h v u hv hu hiv hiu (bChordCrosses_symm.mp hcr)
    intro x y hx hy hix hniy hxy
    have hdy := (hdich y hy).resolve_left hniy
    have hxlt := mem_pairing_lt p (hSsub x hx)
    have hylt := mem_pairing_lt p (hSsub y hy)
    rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- `x.1 < y.1 < x.2 < y.2`: contradicts `y.1` outside `(a₁, a₂)`
      rcases hdy.1 with hy1 | hy1
      · exact not_lt.mpr (hix.1.trans h1).le hy1
      · exact not_lt.mpr (h2.trans hix.2).le hy1
    · -- `y.1 < x.1 < y.2 < x.2`: contradicts `y.2` outside `(a₁, a₂)`
      rcases hdy.2 with hy2 | hy2
      · exact not_lt.mpr (hix.1.trans h2).le hy2
      · exact not_lt.mpr (h3.trans hix.2).le hy2
  -- Show `inside e₁` and `¬ inside e₂`
  have h1in : inside e₁ := by
    rcases hdich e₁ he₁ with hin | hout
    · exact hin
    · exfalso
      rcases hin₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hout.1 with h | h <;> exact not_lt.mpr h.le (by assumption)
      · rcases hout.2 with h | h <;> exact not_lt.mpr h.le (by assumption)
  have h2out : ¬ inside e₂ := by
    intro h2in
    have h2lt := mem_pairing_lt p (hSsub e₂ he₂)
    rcases hout₂ with (h | h) | (h | h)
    · exact not_lt.mpr h.le h2in.1
    · exact not_lt.mpr h.le (h2lt.trans h2in.2)
    · exact not_lt.mpr h.le (h2in.1.trans h2lt)
    · exact not_lt.mpr h.le h2in.2
  have hpath := hconn.2 e₁ he₁ e₂ he₂
  have hpres : ∀ {u v}, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ bChordCrosses x y) u v →
      (inside u ↔ inside v) := by
    intro u v hp
    induction hp with
    | refl => exact Iff.rfl
    | tail _ hlast ih => exact ih.trans (hstep _ _ hlast)
  exact h2out ((hpres hpath).mp h1in)

/-- Total length of a `k`-slot `q`-Hermite + `B` cyclic word `H_{ns 0}(A) B ... H_{ns (k-1)}(A) B`. -/
def blockWordLen {k : ℕ} (ns : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (ns i + 1)

/-- Prefix length before slot `s : Fin k`. -/
def blockSlotOffset {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < s), (ns i + 1)

theorem blockSlotOffset_strictMono {k : ℕ} (ns : Fin k → ℕ) :
    StrictMono (blockSlotOffset ns) := by
  intro a b hab
  unfold blockSlotOffset
  have hsub : Finset.univ.filter (· < a) ⊂ Finset.univ.filter (· < b) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by simp⟩
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hab⟩
  exact Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    (by simp) (Nat.succ_pos _) (fun _ _ _ => Nat.zero_le _)

theorem blockSlotOffset_add_le {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) :
    blockSlotOffset ns s + (ns s + 1) ≤ blockWordLen ns := by
  unfold blockSlotOffset blockWordLen
  have hsub : Finset.univ.filter (· ≤ s) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit : Finset.univ.filter (· ≤ s) = insert s (Finset.univ.filter (· < s)) := by
    ext x; simp [le_iff_eq_or_lt]
  have hnot : s ∉ Finset.univ.filter (· < s) := by simp
  calc (∑ i ∈ Finset.univ.filter (· < s), (ns i + 1)) + (ns s + 1)
      = ∑ i ∈ insert s (Finset.univ.filter (· < s)), (ns i + 1) := by
          rw [Finset.sum_insert hnot, add_comm]
    _ = ∑ i ∈ Finset.univ.filter (· ≤ s), (ns i + 1) := by rw [hsplit]
    _ ≤ ∑ i : Fin k, (ns i + 1) := Finset.sum_le_sum_of_subset hsub

theorem blockSlotOffset_add_le_next {k : ℕ} (ns : Fin k → ℕ) {a b : Fin k} (hab : a < b) :
    blockSlotOffset ns a + (ns a + 1) ≤ blockSlotOffset ns b := by
  unfold blockSlotOffset
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.trans hab⟩
  have hnot : a ∉ Finset.univ.filter (· < a) := by simp
  calc (∑ i ∈ Finset.univ.filter (· < a), (ns i + 1)) + (ns a + 1)
      = ∑ i ∈ insert a (Finset.univ.filter (· < a)), (ns i + 1) := by
          rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ i ∈ Finset.univ.filter (· < b), (ns i + 1) := Finset.sum_le_sum_of_subset hsub

/-- Position of the `s`-th `B` letter in the `k`-slot cyclic word. -/
def bSlotPos {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) : Fin (blockWordLen ns) :=
  ⟨blockSlotOffset ns s + ns s, by have := blockSlotOffset_add_le ns s; omega⟩

theorem bSlotPos_strictMono {k : ℕ} (ns : Fin k → ℕ) : StrictMono (bSlotPos ns) := by
  intro a b hab
  have h := blockSlotOffset_add_le_next ns hab
  exact Fin.mk_lt_mk.mpr (by omega)

/-- Color of position `j : Fin (blockWordLen ns)`: `1` (`B`) if `j` is a `bSlotPos`, else `0` (`A`). -/
def blockColor {k : ℕ} (ns : Fin k → ℕ) (j : Fin (blockWordLen ns)) : Fin 2 :=
  if ∃ s : Fin k, bSlotPos ns s = j then 1 else 0

/-- Slot index of position `j : Fin (blockWordLen ns)`: the unique `s : Fin k` such that
`blockSlotOffset ns s ≤ j.val ≤ (bSlotPos ns s).val`. -/
def blockSlotOf {k : ℕ} (ns : Fin k → ℕ) (j : Fin (blockWordLen ns)) : Fin k :=
  let S := Finset.univ.filter fun s : Fin k => blockSlotOffset ns s ≤ j.val
  have hne : S.Nonempty := by
    by_cases hk : k = 0
    · subst hk; exact (Nat.not_lt_zero j.val (by simpa [blockWordLen] using j.isLt)).elim
    · refine ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      unfold blockSlotOffset
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi; exact absurd (Finset.mem_filter.mp hi).2 (by simp [Fin.lt_def])
  S.max' hne

theorem blockSlotOffset_le_of_blockSlotOf {k : ℕ} (ns : Fin k → ℕ) (j : Fin (blockWordLen ns)) :
    blockSlotOffset ns (blockSlotOf ns j) ≤ j.val := by
  unfold blockSlotOf
  exact (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun s : Fin k => blockSlotOffset ns s ≤ j.val) _)).2

theorem val_le_bSlotPos_blockSlotOf {k : ℕ} (ns : Fin k → ℕ) (j : Fin (blockWordLen ns)) :
    j.val ≤ (bSlotPos ns (blockSlotOf ns j)).val := by
  set s := blockSlotOf ns j with hs
  by_cases hlast : s.val + 1 < k
  · let s' : Fin k := ⟨s.val + 1, hlast⟩
    have hlt : s < s' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.val)
    have hnot : ¬ blockSlotOffset ns s' ≤ j.val := by
      intro hle
      have hle' : s' ≤ s := by
        rw [hs]; unfold blockSlotOf
        exact Finset.le_max' _ s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact not_lt.mpr hle' hlt
    have heq : blockSlotOffset ns s' = blockSlotOffset ns s + (ns s + 1) := by
      unfold blockSlotOffset
      have hset : Finset.univ.filter (· < s') = insert s (Finset.univ.filter (· < s)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff, s']; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    change j.val ≤ blockSlotOffset ns s + ns s
    omega
  · -- `s` is the last slot `k - 1`
    have htot : blockWordLen ns = blockSlotOffset ns s + (ns s + 1) := by
      unfold blockWordLen blockSlotOffset
      have hset : (Finset.univ : Finset (Fin k)) = insert s (Finset.univ.filter (· < s)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.lt_def]; omega
      conv_lhs => rw [hset]
      rw [Finset.sum_insert (by simp), add_comm]
    have hj := j.isLt
    change j.val ≤ blockSlotOffset ns s + ns s
    omega

theorem blockSlotOf_mono {k : ℕ} (ns : Fin k → ℕ) : Monotone (blockSlotOf ns) := by
  intro j₁ j₂ hle
  unfold blockSlotOf
  refine Finset.le_max' _ (blockSlotOf ns j₁) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blockSlotOffset_le_of_blockSlotOf ns j₁).trans hle⟩

theorem blockSlotOf_bSlotPos {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) :
    blockSlotOf ns (bSlotPos ns s) = s := by
  apply le_antisymm
  · by_contra hgt
    have hlt : s < blockSlotOf ns (bSlotPos ns s) := lt_of_not_ge hgt
    have h1 := blockSlotOffset_add_le_next ns hlt
    have h2 : blockSlotOffset ns (blockSlotOf ns (bSlotPos ns s)) ≤ blockSlotOffset ns s + ns s :=
      blockSlotOffset_le_of_blockSlotOf ns (bSlotPos ns s)
    omega
  · unfold blockSlotOf
    refine Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    change blockSlotOffset ns s ≤ blockSlotOffset ns s + ns s; omega

/-- Predicate: `p` has no intra-slot `A`-pairs (matching the `q`-Hermite block-Wick rule). -/
def noIntraSlotA {k : ℕ} (ns : Fin k → ℕ) (p : SynchronizedPairing (blockWordLen ns)) : Prop :=
  ∀ e ∈ p.val, blockColor ns e.1 = 0 → blockSlotOf ns e.1 ≠ blockSlotOf ns e.2

/-- Set of `B`-chords in a pairing `p` of `blockWordLen ns`. -/
def bChordsOf {k : ℕ} (ns : Fin k → ℕ) (p : SynchronizedPairing (blockWordLen ns)) :
    Finset (Fin (blockWordLen ns) × Fin (blockWordLen ns)) :=
  p.val.toFinset.filter fun e => blockColor ns e.1 = 1

/-- Connectedness of the `B`-chord crossing graph `X(β)` for a pairing `p` of `blockWordLen ns`. -/
def hasConnectedBGraph {k : ℕ} (ns : Fin k → ℕ) (p : SynchronizedPairing (blockWordLen ns)) : Prop :=
  chordGraphConnected (bChordsOf ns p)

/-- **Fundamental connected-`B` damping lemma:**
in EVERY matching, intra-slot-free pairing `p` with connected `B`-chord crossing graph,
EVERY `A`-chord `a ∈ p.val` crosses at least one `B`-chord `e ∈ bChordsOf ns p`! -/
theorem hasConnectedBGraph_every_A_crossed {k : ℕ} (ns : Fin k → ℕ)
    (p : SynchronizedPairing (blockWordLen ns))
    (hmatch : synchronizedPairMatches p (blockColor ns))
    (hno : noIntraSlotA ns p) (hconn : hasConnectedBGraph ns p)
    {a : Fin (blockWordLen ns) × Fin (blockWordLen ns)} (ha : a ∈ p.val)
    (ha0 : blockColor ns a.1 = 0) :
    ∃ e ∈ bChordsOf ns p, bChordCrosses a e := by
  have halt : a.1 < a.2 := mem_pairing_lt p ha
  have ha0' : blockColor ns a.2 = 0 := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i
    rw [hi] at hm; exact hm.symm.trans ha0
  have hslot_ne : blockSlotOf ns a.1 ≠ blockSlotOf ns a.2 := hno a ha ha0
  have hslot_lt : blockSlotOf ns a.1 < blockSlotOf ns a.2 :=
    lt_of_le_of_ne (blockSlotOf_mono ns halt.le) hslot_ne
  let b₁ : Fin (blockWordLen ns) := bSlotPos ns (blockSlotOf ns a.1)
  let b₂ : Fin (blockWordLen ns) := bSlotPos ns (blockSlotOf ns a.2)
  have hb₁_ne_a₁ : a.1 ≠ b₁ := fun h => by
    have : blockColor ns b₁ = 1 := by simp [blockColor, b₁]
    rw [← h, ha0] at this; exact absurd this (by decide)
  have hb₂_ne_a₂ : a.2 ≠ b₂ := fun h => by
    have : blockColor ns b₂ = 1 := by simp [blockColor, b₂]
    rw [← h, ha0'] at this; exact absurd this (by decide)
  have ha₁_lt_b₁ : a.1 < b₁ :=
    lt_of_le_of_ne (val_le_bSlotPos_blockSlotOf ns a.1) hb₁_ne_a₁
  have hb₁_lt_a₂ : b₁ < a.2 := by
    have h1 := blockSlotOffset_add_le_next ns hslot_lt
    have h2 := blockSlotOffset_le_of_blockSlotOf ns a.2
    exact Fin.mk_lt_mk.mpr (by
      change blockSlotOffset ns (blockSlotOf ns a.1) + ns (blockSlotOf ns a.1) < a.2.val; omega)
  have ha₂_lt_b₂ : a.2 < b₂ :=
    lt_of_le_of_ne (val_le_bSlotPos_blockSlotOf ns a.2) hb₂_ne_a₂
  obtain ⟨e₁, he₁_mem, he₁_ep⟩ := exists_mem_pairing_of_fin p b₁
  obtain ⟨e₂, he₂_mem, he₂_ep⟩ := exists_mem_pairing_of_fin p b₂
  have hb₁_col : blockColor ns b₁ = 1 := by simp [blockColor, b₁]
  have hb₂_col : blockColor ns b₂ = 1 := by simp [blockColor, b₂]
  have he₁_in : e₁ ∈ bChordsOf ns p := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₁_mem, ?_⟩
    rcases he₁_ep with h | h
    · rwa [h]
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp he₁_mem
      have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i
      rw [hi, h] at hm; exact hm.trans hb₁_col
  have he₂_in : e₂ ∈ bChordsOf ns p := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₂_mem, ?_⟩
    rcases he₂_ep with h | h
    · rwa [h]
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp he₂_mem
      have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i
      rw [hi, h] at hm; exact hm.trans hb₂_col
  have hdisj : ∀ e ∈ bChordsOf ns p, e.1 ≠ a.1 ∧ e.1 ≠ a.2 ∧ e.2 ≠ a.1 ∧ e.2 ≠ a.2 := by
    intro e he
    have he1 : blockColor ns e.1 = 1 := (Finset.mem_filter.mp he).2
    have he2 : blockColor ns e.2 = 1 := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
      have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i
      rw [hi] at hm; exact hm.symm.trans he1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      first | (rw [h, ha0] at he1; exact absurd he1 (by decide))
            | (rw [h, ha0'] at he1; exact absurd he1 (by decide))
            | (rw [h, ha0] at he2; exact absurd he2 (by decide))
            | (rw [h, ha0'] at he2; exact absurd he2 (by decide))
  refine chordGraphConnected_crosses_interval p (fun e he => List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    hconn halt hdisj he₁_in he₂_in ?_ ?_
  · rcases he₁_ep with h | h
    · exact Or.inl ⟨h ▸ ha₁_lt_b₁, h ▸ hb₁_lt_a₂⟩
    · exact Or.inr ⟨h ▸ ha₁_lt_b₁, h ▸ hb₁_lt_a₂⟩
  · rcases he₂_ep with h | h
    · exact Or.inl (Or.inr (h ▸ ha₂_lt_b₂))
    · exact Or.inr (Or.inr (h ▸ ha₂_lt_b₂))

/-- Exact crossing-weight of a single pairing `p` on `blockColor ns` in the `nativeQ q` state. -/
def blockPairingWeight (q : ℝ) {k : ℕ} (ns : Fin k → ℕ)
    (p : SynchronizedPairing (blockWordLen ns)) : ℝ :=
  ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset,
    if replicaOrientedCrossing e f then
      nativeQ q (blockColor ns e.1) (blockColor ns f.1)
    else 1

/-- Pure `A/A` crossing weight of a pairing `p` (keeping only `A`-chords crossing `A`-chords). -/
def blockAAWeight (q : ℝ) {k : ℕ} (ns : Fin k → ℕ)
    (p : SynchronizedPairing (blockWordLen ns)) : ℝ :=
  ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset,
    if replicaOrientedCrossing e f ∧ blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0 then
      q
    else 1

/-- Exact connected-`B` block-Wick coefficient `C_k^B(H_{n_0}, ..., H_{n_{k-1}})`:
sum of `blockPairingWeight q ns p` over all matching, intra-slot-free pairings `p`
whose `B`-chord crossing graph is connected. -/
def connectedBCoeff (q : ℝ) {k : ℕ} (ns : Fin k → ℕ) : ℝ :=
  by
    classical
    exact ((replicaPairings (List.finRange (blockWordLen ns))).attach.map fun p =>
      if synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p then
        blockPairingWeight q ns p
      else 0).sum

/-- Normalized connected `B`-cumulant coefficient `b_n = C_k^B(e_{n_0}, ..., e_{n_{k-1}})`. -/
def connectedBNormCoeff {lam : ℝ} (_hl : 0 < lam) {k : ℕ} (ns : Fin k → ℕ) : ℝ :=
  connectedBCoeff (canonicalHeatQ lam) ns /
    ∏ i : Fin k, Real.sqrt (qFact (canonicalHeatQ lam) (ns i))

/-- Double factorial `(2m - 1)!!` for bounding `|replicaPairings (List.finRange k)|`. -/
def doubleFact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFact n

/-- Number of pairings of a list of length `2m` is `(2m - 1)!!` (and `0` for odd length). -/
theorem replicaPairings_length_le_doubleFact :
    ∀ (l : List α), (replicaPairings l).length ≤ doubleFact (l.length - 1) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil =>
      subst hn; simp [replicaPairings, doubleFact]
    | cons a t =>
      cases t with
      | nil =>
        subst hn; simp [replicaPairings, doubleFact]
      | cons b rest =>
        have hlen : (a :: b :: rest).length = rest.length + 2 := rfl
        rw [hlen] at hn
        subst hn
        rw [replicaPairings, List.length_flatten, List.map_ofFn]
        have hlen_sub : rest.length + 2 - 1 = rest.length + 1 := by omega
        rw [hlen_sub]
        have hsum : (List.ofFn fun j : Fin (b :: rest).length =>
            ((replicaPairings ((b :: rest).eraseIdx j.val)).map
              fun p => (a, (b :: rest).get j) :: p).length).sum ≤
            (b :: rest).length * doubleFact (rest.length - 1) := by
          rw [List.sum_ofFn]
          calc ∑ j : Fin (b :: rest).length,
                ((replicaPairings ((b :: rest).eraseIdx j.val)).map
                  fun p => (a, (b :: rest).get j) :: p).length
              = ∑ j : Fin (b :: rest).length, (replicaPairings ((b :: rest).eraseIdx j.val)).length := by
                simp
            _ ≤ ∑ _j : Fin (b :: rest).length, doubleFact (rest.length - 1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have her_len : ((b :: rest).eraseIdx j.val).length = rest.length := by
                  rw [List.length_eraseIdx_of_lt j.isLt]; simp
                exact her_len ▸ ih rest.length (by omega) ((b :: rest).eraseIdx j.val) her_len
            _ = (b :: rest).length * doubleFact (rest.length - 1) := by
                rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        have hsum' : (List.ofFn (List.length ∘ fun j : Fin (b :: rest).length =>
            (replicaPairings ((b :: rest).eraseIdx j.val)).map
              fun p => (a, (b :: rest).get j) :: p)).sum ≤
            (rest.length + 1) * doubleFact (rest.length - 1) := hsum
        cases rest with
        | nil =>
          simpa [doubleFact] using hsum'
        | cons c rest' =>
          have hdf : doubleFact (rest'.length + 1 + 1) =
              (rest'.length + 2) * doubleFact rest'.length := rfl
          simpa [hdf] using hsum'

/-- Every matching pairing of `blockColor ns` has an even number of `B`-chords (hence `connectedBCoeff`
vanishes for odd `k`, and also for odd total `A`-degree `∑ i, ns i`). -/
theorem connectedBCoeff_odd_k_eq_zero (q : ℝ) {k : ℕ} (hk : Odd k) (ns : Fin k → ℕ) :
    connectedBCoeff q ns = 0 := by
  classical
  unfold connectedBCoeff
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  rw [if_neg]
  rintro ⟨hmatch, _, _⟩
  -- Count the `1`-colored positions in `Fin (blockWordLen ns)`: on one hand `k`, on the other `2 * (bChordsOf ns p).card`!
  let Bpos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => blockColor ns j = 1
  have hBcard : Bpos.card = k := by
    have heq : Bpos = Finset.univ.image (bSlotPos ns) := by
      ext j; simp [Bpos, blockColor]
    rw [heq, Finset.card_image_of_injective _ (bSlotPos_strictMono ns).injective, Finset.card_fin]
  have hBeven : Even Bpos.card := by
    -- Biject `Bpos` with `bChordsOf ns p × Bool` via `replicaPairingEndpoints`
    let e := replicaPairingEndpoints p.val p.property
    let S_idx : Finset (Fin p.val.length) := Finset.univ.filter fun i => blockColor ns (p.val.get i).1 = 1
    have hbij : Bpos.card = 2 * S_idx.card := by
      have hcard_prod : (S_idx ×ˢ (Finset.univ : Finset Bool)).card = 2 * S_idx.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      rw [← hcard_prod]
      refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
      · intro j hj
        have hj1 : blockColor ns j = 1 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch (e.symm j).1
        cases hb : (e.symm j).2 with
        | false =>
          have heq : (p.val.get (e.symm j).1).1 = j := by
            rw [← replica_pairing_endpoints_false p.val p.property, ← hb, e.apply_symm_apply]
          rwa [heq]
        | true =>
          have heq : (p.val.get (e.symm j).1).2 = j := by
            rw [← replica_pairing_endpoints_true p.val p.property, ← hb, e.apply_symm_apply]
          rwa [hm, heq]
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro ib hib
        have hi : blockColor ns (p.val.get ib.1).1 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hib).1).2
        refine ⟨e ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply ib⟩
        rcases ib with ⟨i, b⟩
        cases b with
        | false => rw [replica_pairing_endpoints_false]; exact hi
        | true =>
          rw [replica_pairing_endpoints_true]
          exact ((synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i).symm.trans hi
    rw [hbij]; exact even_two_mul _
  rw [hBcard] at hBeven
  exact Nat.not_even_iff_odd.mpr hk hBeven

theorem connectedBCoeff_odd_deg_eq_zero (q : ℝ) {k : ℕ} {ns : Fin k → ℕ}
    (hN : Odd (∑ i : Fin k, ns i)) :
    connectedBCoeff q ns = 0 := by
  classical
  unfold connectedBCoeff
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  rw [if_neg]
  rintro ⟨hmatch, _, _⟩
  let Apos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => blockColor ns j = 0
  have hAcard : Apos.card = ∑ i : Fin k, ns i := by
    let Bpos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => blockColor ns j = 1
    have hBcard : Bpos.card = k := by
      have heq : Bpos = Finset.univ.image (bSlotPos ns) := by ext j; simp [Bpos, blockColor]
      rw [heq, Finset.card_image_of_injective _ (bSlotPos_strictMono ns).injective, Finset.card_fin]
    have hdisj : Disjoint Apos Bpos := by
      refine Finset.disjoint_filter.mpr fun j _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : Apos ∪ Bpos = Finset.univ := by
      ext j; simp only [Apos, Bpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hlt := (blockColor ns j).isLt
      rcases (blockColor ns j) with ⟨_ | _ | _, _⟩
      · simp
      · simp
      · omega
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hBcard] at htot
    have hsum_add : blockWordLen ns = (∑ i : Fin k, ns i) + k := by
      unfold blockWordLen
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  have hAeven : Even Apos.card := by
    let e := replicaPairingEndpoints p.val p.property
    let S_idx : Finset (Fin p.val.length) := Finset.univ.filter fun i => blockColor ns (p.val.get i).1 = 0
    have hbij : Apos.card = 2 * S_idx.card := by
      have hcard_prod : (S_idx ×ˢ (Finset.univ : Finset Bool)).card = 2 * S_idx.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      rw [← hcard_prod]
      refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
      · intro j hj
        have hj0 : blockColor ns j = 0 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch (e.symm j).1
        cases hb : (e.symm j).2 with
        | false =>
          have heq : (p.val.get (e.symm j).1).1 = j := by
            rw [← replica_pairing_endpoints_false p.val p.property, ← hb, e.apply_symm_apply]
          rwa [heq]
        | true =>
          have heq : (p.val.get (e.symm j).1).2 = j := by
            rw [← replica_pairing_endpoints_true p.val p.property, ← hb, e.apply_symm_apply]
          rwa [hm, heq]
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro ib hib
        have hi : blockColor ns (p.val.get ib.1).1 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hib).1).2
        refine ⟨e ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply ib⟩
        rcases ib with ⟨i, b⟩
        cases b with
        | false => rw [replica_pairing_endpoints_false]; exact hi
        | true =>
          rw [replica_pairing_endpoints_true]
          exact ((synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i).symm.trans hi
    rw [hbij]; exact even_two_mul _
  rw [hAcard] at hAeven
  exact Nat.not_even_iff_odd.mpr hN hAeven

/-- Pointwise crossing-weight damping: for every matching, intra-slot-free, connected-`B` pairing `p`
and `q ∈ [0, 1]`,
`0 ≤ blockPairingWeight q ns p ≤ q ^ (∑ i, ns i) * blockAAWeight q ns p`. -/
theorem blockPairingWeight_le_damp_AA {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (ns : Fin k → ℕ) (p : SynchronizedPairing (blockWordLen ns))
    (hmatch : synchronizedPairMatches p (blockColor ns))
    (hno : noIntraSlotA ns p) (hconn : hasConnectedBGraph ns p) :
    0 ≤ blockPairingWeight q ns p ∧
      blockPairingWeight q ns p ≤ q ^ (∑ i : Fin k, ns i) * blockAAWeight q ns p := by
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hq4_le : q ^ 4 ≤ 1 := by nlinarith [sq_nonneg q]
  have hnat_range : ∀ c₁ c₂ : Fin 2, 0 ≤ nativeQ q c₁ c₂ ∧ nativeQ q c₁ c₂ ≤ 1 := fun c₁ c₂ =>
    nativeQ_mem_Icc hq0 hq1 c₁ c₂
  have hnn : 0 ≤ blockPairingWeight q ns p := by
    unfold blockPairingWeight
    refine Finset.prod_nonneg fun e _ => Finset.prod_nonneg fun f _ => ?_
    split_ifs
    · exact (hnat_range _ _).1
    · exact zero_le_one
  refine ⟨hnn, ?_⟩
  -- Split the product over `(e, f) ∈ S × S` into `AA` pairs and non-`AA` pairs!
  let S := p.val.toFinset
  let SA := S.filter fun e => blockColor ns e.1 = 0
  let SB := bChordsOf ns p
  have hAcard : 2 * SA.card = ∑ i : Fin k, ns i := by
    let Apos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => blockColor ns j = 0
    have hApos : Apos.card = ∑ i : Fin k, ns i := by
      let Bpos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => blockColor ns j = 1
      have hBcard : Bpos.card = k := by
        have heq : Bpos = Finset.univ.image (bSlotPos ns) := by ext j; simp [Bpos, blockColor]
        rw [heq, Finset.card_image_of_injective _ (bSlotPos_strictMono ns).injective, Finset.card_fin]
      have hdisj : Disjoint Apos Bpos :=
        Finset.disjoint_filter.mpr fun j _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
      have hunion : Apos ∪ Bpos = Finset.univ := by
        ext j; simp only [Apos, Bpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases (blockColor ns j) with ⟨_ | _ | _, hlt⟩
        · simp
        · simp
        · omega
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hBcard] at htot
      have hsum_add : blockWordLen ns = (∑ i : Fin k, ns i) + k := by
        unfold blockWordLen
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      omega
    rw [← hApos]
    let e := replicaPairingEndpoints p.val p.property
    have hnodup : p.val.Nodup :=
      (replica_pairings_ordered _ (replica_finRange_pairwise_lt _) p.val p.property).2.imp
        fun {x y} (h : x.1 < y.1) (heq : x = y) => lt_irrefl x.1 (heq ▸ h)
    let S_idx : Finset (Fin p.val.length) := Finset.univ.filter fun i => blockColor ns (p.val.get i).1 = 0
    have hSA_eq : SA.card = S_idx.card := by
      refine Finset.card_bij (fun pr _ => ⟨p.val.idxOf pr, List.idxOf_lt_length_iff.mpr
          (List.mem_toFinset.mp (Finset.mem_filter.mp ‹_›).1)⟩) ?_ ?_ ?_
      · intro pr hpr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem := List.mem_toFinset.mp (Finset.mem_filter.mp hpr).1
        have hget : p.val.get ⟨p.val.idxOf pr, List.idxOf_lt_length_iff.mpr hmem⟩ = pr := by
          simp [List.get_eq_getElem]
        rw [hget]; exact (Finset.mem_filter.mp hpr).2
      · intro pr₁ hpr₁ pr₂ hpr₂ heq
        have hm₁ := List.mem_toFinset.mp (Finset.mem_filter.mp hpr₁).1
        have hm₂ := List.mem_toFinset.mp (Finset.mem_filter.mp hpr₂).1
        have h1 : p.val[p.val.idxOf pr₁]'(List.idxOf_lt_length_iff.mpr hm₁) = pr₁ := List.getElem_idxOf _
        have h2 : p.val[p.val.idxOf pr₂]'(List.idxOf_lt_length_iff.mpr hm₂) = pr₂ := List.getElem_idxOf _
        have hidx : p.val.idxOf pr₁ = p.val.idxOf pr₂ := congrArg Fin.val heq
        rw [← h1, ← h2]; simp only [hidx]
      · intro i hi
        refine ⟨p.val.get i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _),
          (Finset.mem_filter.mp hi).2⟩, ?_⟩
        apply Fin.ext
        change List.idxOf (p.val[i.val]'i.isLt) p.val = i.val
        exact List.Nodup.idxOf_getElem hnodup i.val i.isLt
    rw [hSA_eq]
    have hcard_prod : (S_idx ×ˢ (Finset.univ : Finset Bool)).card = 2 * S_idx.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    rw [← hcard_prod]
    symm
    refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      have hj0 : blockColor ns j = 0 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hm := (synchronized_pair_matches_iff p (blockColor ns)).mp hmatch (e.symm j).1
      cases hb : (e.symm j).2 with
      | false =>
        have heq : (p.val.get (e.symm j).1).1 = j := by
          rw [← replica_pairing_endpoints_false p.val p.property, ← hb, e.apply_symm_apply]
        rwa [heq]
      | true =>
        have heq : (p.val.get (e.symm j).1).2 = j := by
          rw [← replica_pairing_endpoints_true p.val p.property, ← hb, e.apply_symm_apply]
        rwa [hm, heq]
    · intro j₁ _ j₂ _ h; exact e.symm.injective h
    · intro ib hib
      have hi : blockColor ns (p.val.get ib.1).1 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hib).1).2
      refine ⟨e ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply ib⟩
      rcases ib with ⟨i, b⟩
      cases b with
      | false => rw [replica_pairing_endpoints_false]; exact hi
      | true =>
        rw [replica_pairing_endpoints_true]
        exact ((synchronized_pair_matches_iff p (blockColor ns)).mp hmatch i).symm.trans hi
  -- Factor `blockPairingWeight = blockAAWeight * blockNonAAWeight`, and show `blockNonAAWeight ≤ (q^2)^SA.card`!
  let wNonAA (e f : Fin (blockWordLen ns) × Fin (blockWordLen ns)) : ℝ :=
    if replicaOrientedCrossing e f ∧ ¬ (blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0) then
      nativeQ q (blockColor ns e.1) (blockColor ns f.1)
    else 1
  have hfac : blockPairingWeight q ns p =
      (∏ e ∈ S, ∏ f ∈ S, wNonAA e f) * blockAAWeight q ns p := by
    unfold blockPairingWeight blockAAWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun f _ => ?_
    dsimp only [wNonAA]
    by_cases hcr : replicaOrientedCrossing e f
    · by_cases h00 : blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0
      · rw [if_pos hcr, if_neg (by simp [h00]), if_pos ⟨hcr, h00⟩, one_mul, h00.1, h00.2]; rfl
      · rw [if_pos hcr, if_pos ⟨hcr, h00⟩, if_neg (by simp [h00]), mul_one]
    · simp [hcr]
  rw [hfac, ← hAcard, pow_mul]
  have hAA_nn : 0 ≤ blockAAWeight q ns p := by
    unfold blockAAWeight
    refine Finset.prod_nonneg fun e _ => Finset.prod_nonneg fun f _ => ?_
    split_ifs <;> linarith
  refine mul_le_mul_of_nonneg_right ?_ hAA_nn
  -- For each `a ∈ SA`, pick one crossing `B`-chord `witness a ∈ SB`; the oriented pair `(a, witness a)` or `(witness a, a)` lies in `S × S` and has weight `q^2`!
  have hw_range : ∀ x : (Fin (blockWordLen ns) × Fin (blockWordLen ns)) ×
      (Fin (blockWordLen ns) × Fin (blockWordLen ns)), 0 ≤ wNonAA x.1 x.2 ∧ wNonAA x.1 x.2 ≤ 1 := by
    intro x; dsimp only [wNonAA]
    split_ifs
    · exact hnat_range _ _
    · exact ⟨zero_le_one, le_rfl⟩
  classical
  let witness (a : Fin (blockWordLen ns) × Fin (blockWordLen ns)) :
      (Fin (blockWordLen ns) × Fin (blockWordLen ns)) × (Fin (blockWordLen ns) × Fin (blockWordLen ns)) :=
    if ha : a ∈ SA then
      let b := Classical.choose (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
      if replicaOrientedCrossing a b then (a, b) else (b, a)
    else (a, a)
  have hw_mem : ∀ a ∈ SA, witness a ∈ S ×ˢ S := by
    intro a ha
    dsimp only [witness]
    rw [dif_pos ha]
    have hb_in : Classical.choose (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2) ∈ SB :=
      (Classical.choose_spec (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)).1
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : _ ∈ S := (Finset.mem_filter.mp hb_in).1
    split_ifs <;> exact Finset.mem_product.mpr (by constructor <;> assumption)
  have hw_inj : Set.InjOn witness ↑SA := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ SA := ha₁
    have ha₂' : a₂ ∈ SA := ha₂
    dsimp only [witness] at heq
    rw [dif_pos ha₁', dif_pos ha₂'] at heq
    set b₁ := Classical.choose (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha₁').1) (Finset.mem_filter.mp ha₁').2)
    set b₂ := Classical.choose (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha₂').1) (Finset.mem_filter.mp ha₂').2)
    have hb₁_col : blockColor ns b₁.1 = 1 :=
      (Finset.mem_filter.mp (Classical.choose_spec (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha₁').1) (Finset.mem_filter.mp ha₁').2)).1).2
    have hb₂_col : blockColor ns b₂.1 = 1 :=
      (Finset.mem_filter.mp (Classical.choose_spec (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha₂').1) (Finset.mem_filter.mp ha₂').2)).1).2
    have ha₁_col : blockColor ns a₁.1 = 0 := (Finset.mem_filter.mp ha₁').2
    have ha₂_col : blockColor ns a₂.1 = 0 := (Finset.mem_filter.mp ha₂').2
    split_ifs at heq with h1 h2
    · exact congrArg Prod.fst heq
    · have hfst : a₁ = b₂ := congrArg Prod.fst heq
      rw [hfst, hb₂_col] at ha₁_col; exact absurd ha₁_col (by decide)
    · have hfst : b₁ = a₂ := congrArg Prod.fst heq
      rw [hfst, ha₂_col] at hb₁_col; exact absurd hb₁_col (by decide)
    · exact congrArg Prod.snd heq
  have hw_val : ∀ a ∈ SA, wNonAA (witness a).1 (witness a).2 = q ^ 2 := by
    intro a ha
    dsimp only [witness]
    rw [dif_pos ha]
    set b := Classical.choose (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
    have hspec := Classical.choose_spec (hasConnectedBGraph_every_A_crossed ns p hmatch hno hconn
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
    have ha_col : blockColor ns a.1 = 0 := (Finset.mem_filter.mp ha).2
    have hb_col : blockColor ns b.1 = 1 := (Finset.mem_filter.mp hspec.1).2
    dsimp only [wNonAA]
    by_cases hcr : replicaOrientedCrossing a b
    · rw [if_pos hcr, if_pos ⟨hcr, by simp [hb_col]⟩, ha_col, hb_col]; rfl
    · have hcr' : replicaOrientedCrossing b a := hspec.2.resolve_left hcr
      rw [if_neg hcr, if_pos ⟨hcr', by simp [hb_col]⟩, hb_col, ha_col]; rfl
  -- Restrict product on `S ×ˢ S` to `SA.image witness` (all other factors are in `[0, 1]`)
  have hsub : SA.image witness ⊆ S ×ˢ S := by
    intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hw_mem a ha
  rw [← Finset.prod_product']
  calc ∏ x ∈ S ×ˢ S, wNonAA x.1 x.2
      = (∏ x ∈ SA.image witness, wNonAA x.1 x.2) *
          (∏ x ∈ (S ×ˢ S) \ SA.image witness, wNonAA x.1 x.2) :=
        (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
    _ ≤ (∏ x ∈ SA.image witness, wNonAA x.1 x.2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun x _ => (hw_range x).1)
        exact Finset.prod_le_one (fun x _ => (hw_range x).1) (fun x _ => (hw_range x).2)
    _ = ∏ a ∈ SA, wNonAA (witness a).1 (witness a).2 := by
        rw [mul_one, Finset.prod_image hw_inj]
    _ = ∏ _a ∈ SA, q ^ 2 := Finset.prod_congr rfl fun a ha => hw_val a ha
    _ = (q ^ 2) ^ SA.card := by rw [Finset.prod_const]

/-- Helper: product of `A`-Hermite polynomials in `SynchronizedAlgebra 2`,
`∏_i qHermiteAlg q (ns i)`. -/
def pureAProductWord (q : ℝ) {k : ℕ} (ns : Fin k → ℕ) : SynchronizedAlgebra 2 :=
  (List.ofFn fun i : Fin k => qHermiteAlg (c := 2) q (ns i)).prod

/-- The all-`A` block-Wick sum of `blockAAWeight` over no-intra-slot `A`-pairings on `Fin (∑ i, ns i)`
equals `synchronizedTrace (nativeQ q) (pureAProductWord q ns)`!
We prove this for a general list of block lengths `bs : List ℕ` via the 3-term `q`-Hermite recurrence
`H_{n+1}(A) = A H_n(A) - [n]_q H_{n-1}(A)`! -/
def slotListLen (bs : List ℕ) : ℕ := bs.sum

/-- Block index of position `j < bs.sum` in a list of `A`-block lengths `bs`. -/
def slotIdxOfList : (bs : List ℕ) → (j : ℕ) → ℕ
  | [], _ => 0
  | n :: rest, j => if j < n then 0 else 1 + slotIdxOfList rest (j - n)

/-- No-intra-block pairing predicate for a list of `A`-block lengths `bs`. -/
def noIntraBlockList (bs : List ℕ) (p : SynchronizedPairing bs.sum) : Prop :=
  ∀ e ∈ p.val, slotIdxOfList bs e.1.val ≠ slotIdxOfList bs e.2.val

/-- Pure-`A` block-Wick sum `∑_{p no-intra-block} q^{cr(p)}`. -/
def pureABlockWickSum (q : ℝ) (bs : List ℕ) : ℝ :=
  by
    classical
    exact ((replicaPairings (List.finRange bs.sum)).attach.map fun p =>
      if noIntraBlockList bs p then
        ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset,
          if replicaOrientedCrossing e f then q else 1
      else 0).sum

/-- Exact membership characterization of `replicaPairings (a :: t)`. -/
private theorem mem_replicaPairings_cons {X : Type*} (a : X) (t : List X) (p : List (X × X)) :
    p ∈ replicaPairings (a :: t) ↔
      ∃ (j : Fin t.length) (r : List (X × X)),
        r ∈ replicaPairings (t.eraseIdx j.val) ∧ (a, t.get j) :: r = p := by
  rw [replicaPairings, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hpl⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpl
    exact ⟨j, r, hr, rfl⟩
  · rintro ⟨j, r, hr, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_map.mpr ⟨r, hr, rfl⟩⟩

/-- Fixed-point-free involutions on `Fin N`, canonically equivalent to `SynchronizedPairing N`. -/
def FpfInvolution (N : ℕ) :=
  {f : Fin N → Fin N // (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x)}

/-- Two pairings of a strictly increasing list with the same set of pairs are identical. -/
private theorem replicaPairings_ext_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ (l : List α), l.Pairwise (· < ·) →
      ∀ p₁ ∈ replicaPairings l, ∀ p₂ ∈ replicaPairings l,
        (∀ e, e ∈ p₁ ↔ e ∈ p₂) → p₁ = p₂ := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hpw p₁ hp₁ p₂ hp₂ hext
    cases l with
    | nil =>
      simp [replicaPairings] at hp₁ hp₂
      rw [hp₁, hp₂]
    | cons a t =>
      obtain ⟨j₁, r₁, hr₁, rfl⟩ := (mem_replicaPairings_cons a t p₁).mp hp₁
      obtain ⟨j₂, r₂, hr₂, rfl⟩ := (mem_replicaPairings_cons a t p₂).mp hp₂
      have hpw_cons := List.pairwise_cons.mp hpw
      have hnd_t : t.Nodup := hpw_cons.2.imp fun h => ne_of_lt h
      have hmem_of_pair : ∀ (u : List α) (r : List (α × α)), r ∈ replicaPairings u →
          ∀ e ∈ r, e.1 ∈ u ∧ e.2 ∈ u := by
        intro u r hr e he
        have hperm := replica_pairing_perm u r hr
        exact ⟨hperm.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
          hperm.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩
      have ha_not_t : a ∉ t := fun h => lt_irrefl a (hpw_cons.1 a h)
      have hj12_val : t.get j₁ = t.get j₂ := by
        have hm := (hext (a, t.get j₁)).mp List.mem_cons_self
        rcases List.mem_cons.mp hm with h | h
        · exact (Prod.mk.inj h).2
        · exfalso
          have h1 := (hmem_of_pair (t.eraseIdx j₂.val) r₂ hr₂ (a, t.get j₁) h).1
          exact ha_not_t (List.mem_of_mem_eraseIdx h1)
      have hj12 : j₁ = j₂ := hnd_t.get_inj_iff.mp hj12_val
      subst hj12
      have hpw_er : (t.eraseIdx j₁.val).Pairwise (· < ·) :=
        hpw_cons.2.sublist (List.eraseIdx_sublist _ _)
      have hr_ext : ∀ e, e ∈ r₁ ↔ e ∈ r₂ := by
        intro e
        by_cases h : e = (a, t.get j₁)
        · subst h
          have h1 : (a, t.get j₁) ∉ r₁ := fun hm =>
            ha_not_t (List.mem_of_mem_eraseIdx (hmem_of_pair _ r₁ hr₁ _ hm).1)
          have h2 : (a, t.get j₁) ∉ r₂ := fun hm =>
            ha_not_t (List.mem_of_mem_eraseIdx (hmem_of_pair _ r₂ hr₂ _ hm).1)
          exact iff_of_false h1 h2
        · have he := hext e
          simp only [List.mem_cons] at he
          exact ⟨fun h1 => (he.mp (Or.inr h1)).resolve_left h,
                 fun h2 => (he.mpr (Or.inr h2)).resolve_left h⟩
      have hlen_er : (t.eraseIdx j₁.val).length < n := by
        rw [List.length_eraseIdx_of_lt j₁.isLt, ← hn]; simp
      have hr_eq : r₁ = r₂ :=
        ih _ hlen_er (t.eraseIdx j₁.val) rfl hpw_er r₁ hr₁ r₂ hr₂ hr_ext
      rw [hr_eq]

/-- Every fixed-point-free involution on a strictly increasing list arises from a pairing in `replicaPairings`. -/
private theorem exists_replicaPairing_of_fpf {α : Type*} [LinearOrder α] :
    ∀ (l : List α), l.Pairwise (· < ·) →
      ∀ (f : α → α), (∀ x ∈ l, f x ∈ l ∧ f (f x) = x ∧ f x ≠ x) →
        ∃ p ∈ replicaPairings l, ∀ a b, (a, b) ∈ p ↔ a ∈ l ∧ a < b ∧ f a = b := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hpw f hf
    cases l with
    | nil =>
      exact ⟨[], by simp [replicaPairings], fun a b => by simp⟩
    | cons a t =>
      have hpw_cons := List.pairwise_cons.mp hpw
      have hnd_t : t.Nodup := hpw_cons.2.imp fun h => ne_of_lt h
      obtain ⟨hfa_mem, hfa_inv, hfa_ne⟩ := hf a List.mem_cons_self
      have hfa_t : f a ∈ t := (List.mem_cons.mp hfa_mem).resolve_left hfa_ne
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hfa_t
      have her_eq : t.eraseIdx j.val = t.erase (f a) := by
        rw [← hj]
        have haux : ∀ (u : List α), u.Nodup → ∀ (i : Fin u.length), u.eraseIdx i.val = u.erase (u.get i) := by
          intro u
          induction u with
          | nil => intro _ i; exact Fin.elim0 i
          | cons c cs ihu =>
            intro hnd i
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp
            · have hne : c ≠ cs.get i' := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.get_mem _ _)
              change c :: cs.eraseIdx i'.val = (c :: cs).erase (cs.get i')
              rw [List.erase_cons, beq_eq_false_iff_ne.mpr hne, ihu (List.nodup_cons.mp hnd).2 i']
              rfl
        exact haux t hnd_t j
      have hpw_er : (t.eraseIdx j.val).Pairwise (· < ·) :=
        hpw_cons.2.sublist (List.eraseIdx_sublist _ _)
      have hnot_mem_er : f a ∉ t.erase (f a) := by
        have haux : ∀ (u : List α), u.Nodup → ∀ y, y ∉ u.erase y := by
          intro u
          induction u with
          | nil => intro _ _; simp
          | cons c cs ihu =>
            intro hnd y
            by_cases hcy : c = y
            · subst hcy; simp [(List.nodup_cons.mp hnd).1]
            · rw [List.erase_cons_tail (by simp [hcy])]
              simp [Ne.symm hcy, ihu (List.nodup_cons.mp hnd).2 y]
        exact haux t hnd_t (f a)
      have hf_er : ∀ x ∈ t.eraseIdx j.val, f x ∈ t.eraseIdx j.val ∧ f (f x) = x ∧ f x ≠ x := by
        intro x hx
        rw [her_eq] at hx ⊢
        have hx_t : x ∈ t := List.mem_of_mem_erase hx
        have hx_ne_fa : x ≠ f a := fun h => hnot_mem_er (h ▸ hx)
        obtain ⟨hfx_mem, hfx_inv, hfx_ne⟩ := hf x (List.mem_cons_of_mem a hx_t)
        have hfx_ne_a : f x ≠ a := fun h => hx_ne_fa (by rw [← hfx_inv, h])
        have hfx_t : f x ∈ t := (List.mem_cons.mp hfx_mem).resolve_left hfx_ne_a
        have hfx_ne_fa : f x ≠ f a := fun h => by
          have : x = a := by rw [← hfx_inv, h, hfa_inv]
          exact lt_irrefl a (this ▸ hpw_cons.1 x hx_t)
        exact ⟨(List.mem_erase_of_ne hfx_ne_fa).mpr hfx_t, hfx_inv, hfx_ne⟩
      have hlen_er : (t.eraseIdx j.val).length < n := by
        rw [List.length_eraseIdx_of_lt j.isLt, ← hn]; simp
      obtain ⟨r, hr, hr_spec⟩ := ih _ hlen_er (t.eraseIdx j.val) rfl hpw_er f hf_er
      refine ⟨(a, t.get j) :: r, (mem_replicaPairings_cons a t _).mpr ⟨j, r, hr, rfl⟩, ?_⟩
      intro x y
      rw [hj]
      simp only [List.mem_cons, Prod.mk.injEq, hr_spec, her_eq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hx_er, hxy, hfxy⟩)
        · exact ⟨Or.inl rfl, hpw_cons.1 (f x) hfa_t, rfl⟩
        · exact ⟨Or.inr (List.mem_of_mem_erase hx_er), hxy, hfxy⟩
      · rintro ⟨hx_mem, hxy, hfxy⟩
        rcases hx_mem with rfl | hx_t
        · exact Or.inl ⟨rfl, hfxy.symm⟩
        · right
          have hx_ne_fa : x ≠ f a := fun h => by
            have : y = a := by rw [← hfxy, h, hfa_inv]
            exact not_lt.mpr (hpw_cons.1 x hx_t).le (this ▸ hxy)
          exact ⟨(List.mem_erase_of_ne hx_ne_fa).mpr hx_t, hxy, hfxy⟩

/-- Canonical bijection `SynchronizedPairing N ≃ FpfInvolution N` via `pairPartner`. -/
def pairPartnerEquiv (N : ℕ) : SynchronizedPairing N ≃ FpfInvolution N :=
  Equiv.ofBijective
    (fun p => ⟨pairPartner p, pairPartner_involutive p, pairPartner_ne p⟩)
    ⟨by
      intro p₁ p₂ heq
      have hfn : pairPartner p₁ = pairPartner p₂ := congrArg Subtype.val heq
      apply Subtype.ext
      refine replicaPairings_ext_of_pairwise_lt (List.finRange N) (replica_finRange_pairwise_lt N)
        p₁.val p₁.property p₂.val p₂.property fun e => ?_
      rw [mem_pairing_iff_pairPartner, mem_pairing_iff_pairPartner, hfn],
     by
      rintro ⟨f, hinv, hne⟩
      obtain ⟨p, hp, hspec⟩ := exists_replicaPairing_of_fpf (List.finRange N)
        (replica_finRange_pairwise_lt N) f (fun x _ => ⟨List.mem_finRange _, hinv x, hne x⟩)
      refine ⟨⟨p, hp⟩, Subtype.ext (funext fun x => ?_)⟩
      change pairPartner ⟨p, hp⟩ x = f x
      rcases lt_or_gt_of_ne (hne x) with hlt | hgt
      · have h1 := ((mem_pairing_iff_pairPartner ⟨p, hp⟩ (f x) x).mp
          ((hspec (f x) x).mpr ⟨List.mem_finRange _, hlt, hinv x⟩)).2
        have := congrArg (pairPartner ⟨p, hp⟩) h1
        rw [pairPartner_involutive] at this
        exact this.symm
      · exact ((mem_pairing_iff_pairPartner ⟨p, hp⟩ x (f x)).mp
          ((hspec x (f x)).mpr ⟨List.mem_finRange _, hgt, rfl⟩)).2⟩

theorem pairPartnerEquiv_apply {N : ℕ} (p : SynchronizedPairing N) :
    (pairPartnerEquiv N p).val = pairPartner p := rfl

/-- Exact identity: `pureABlockWickSum q (n :: rest)` satisfies the `q`-Hermite 3-term recurrence
against inserting a singleton `1`-block at the head! -/
theorem pureABlockWickSum_one_cons (q : ℝ) (n : ℕ) (rest : List ℕ) :
    pureABlockWickSum q (1 :: n :: rest) =
      pureABlockWickSum q ((n + 1) :: rest) +
        qInt q n * pureABlockWickSum q ((n - 1) :: rest) := by
  classical
  cases n with
  | zero =>
    simp only [qInt, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, zero_add]
    unfold pureABlockWickSum
    have hsum : (1 :: 0 :: rest).sum = (1 :: rest).sum := by simp
    have hslot : ∀ j j' : ℕ,
        slotIdxOfList (1 :: 0 :: rest) j = slotIdxOfList (1 :: 0 :: rest) j' ↔
        slotIdxOfList (1 :: rest) j = slotIdxOfList (1 :: rest) j' := by
      intro j j'
      by_cases h1 : j < 1 <;> by_cases h2 : j' < 1
      · simp [slotIdxOfList, h1, h2]
      · simp only [slotIdxOfList, h1, h2, ↓reduceIte, not_lt_zero', Nat.sub_zero]; omega
      · simp only [slotIdxOfList, h1, h2, ↓reduceIte, not_lt_zero', Nat.sub_zero]; omega
      · simp [slotIdxOfList, h1, h2]
    refine castPairing_sum hsum _ _ fun p => ?_
    have hiff : noIntraBlockList (1 :: 0 :: rest) p ↔ noIntraBlockList (1 :: rest) (castPairing hsum p) := by
      unfold noIntraBlockList
      constructor
      · intro h e he
        have he' := (castPairing_val_mem hsum p e).mp he
        exact mt (hslot e.1.val e.2.val).mpr (by simpa using h _ he')
      · intro h e he
        have he' : (e.1.cast hsum, e.2.cast hsum) ∈ (castPairing hsum p).val := by
          rw [castPairing_val_mem]; simpa using he
        exact mt (hslot e.1.val e.2.val).mp (by simpa using h _ he')
    rw [hiff]
    split_ifs
    · exact castPairing_crW q hsum p
    · rfl
  | succ m =>
    let L := (1 :: (m + 1) :: rest).sum
    have hL : L = (m + 2) + rest.sum := by simp [L]; omega
    let crW {M : ℕ} (p : SynchronizedPairing M) : ℝ :=
      ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset, if replicaOrientedCrossing e f then q else 1
    have hLpos : 0 < L := by omega
    let z0 : Fin L := ⟨0, hLpos⟩
    have hsum_eq : (1 :: (m + 1) :: rest).sum = ((m + 2) :: rest).sum := by simp; omega
    have hslot_cmp : ∀ (j₁ j₂ : Fin L),
        slotIdxOfList (1 :: (m + 1) :: rest) j₁.val = slotIdxOfList (1 :: (m + 1) :: rest) j₂.val ↔
        (j₁.val = 0 ∧ j₂.val = 0) ∨
        (1 ≤ j₁.val ∧ j₁.val < m + 2 ∧ 1 ≤ j₂.val ∧ j₂.val < m + 2) ∨
        (m + 2 ≤ j₁.val ∧ m + 2 ≤ j₂.val ∧
          slotIdxOfList rest (j₁.val - (m + 2)) = slotIdxOfList rest (j₂.val - (m + 2))) := by
      intro j₁ j₂
      by_cases h10 : j₁.val = 0 <;> by_cases h20 : j₂.val = 0
      · simp [slotIdxOfList, h10, h20]
      · simp only [slotIdxOfList, show j₁.val < 1 by omega, show ¬ j₂.val < 1 by omega, ↓reduceIte]
        constructor
        · intro h; omega
        · rintro (⟨_, h⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _⟩) <;> omega
      · simp only [slotIdxOfList, show ¬ j₁.val < 1 by omega, show j₂.val < 1 by omega, ↓reduceIte]
        constructor
        · intro h; omega
        · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩) <;> omega
      · have h1ge : 1 ≤ j₁.val := by omega
        have h2ge : 1 ≤ j₂.val := by omega
        by_cases h1m : j₁.val < m + 2 <;> by_cases h2m : j₂.val < m + 2
        · simp [slotIdxOfList, show ¬ j₁.val < 1 by omega, show ¬ j₂.val < 1 by omega,
            show j₁.val - 1 < m + 1 by omega, show j₂.val - 1 < m + 1 by omega, h1ge, h2ge, h1m, h2m]
        · simp only [slotIdxOfList, show ¬ j₁.val < 1 by omega, show ¬ j₂.val < 1 by omega,
            show j₁.val - 1 < m + 1 by omega, show ¬ j₂.val - 1 < m + 1 by omega, ↓reduceIte]
          constructor
          · intro h; omega
          · rintro (⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨h, _, _⟩) <;> omega
        · simp only [slotIdxOfList, show ¬ j₁.val < 1 by omega, show ¬ j₂.val < 1 by omega,
            show ¬ j₁.val - 1 < m + 1 by omega, show j₂.val - 1 < m + 1 by omega, ↓reduceIte]
          constructor
          · intro h; omega
          · rintro (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _⟩) <;> omega
        · simp only [slotIdxOfList, show ¬ j₁.val < 1 by omega, show ¬ j₂.val < 1 by omega,
            show ¬ j₁.val - 1 < m + 1 by omega, show ¬ j₂.val - 1 < m + 1 by omega, ↓reduceIte,
            add_right_inj, h10, h20, false_or, h1m, h2m, and_false, not_lt.mp h1m,
            not_lt.mp h2m, true_and]
          rw [show j₁.val - 1 - (m + 1) = j₁.val - (m + 2) by omega,
              show j₂.val - 1 - (m + 1) = j₂.val - (m + 2) by omega]
    have hslot_cmp2 : ∀ (j₁ j₂ : Fin ((m + 2) :: rest).sum),
        slotIdxOfList ((m + 2) :: rest) j₁.val = slotIdxOfList ((m + 2) :: rest) j₂.val ↔
        (j₁.val < m + 2 ∧ j₂.val < m + 2) ∨
        (m + 2 ≤ j₁.val ∧ m + 2 ≤ j₂.val ∧
          slotIdxOfList rest (j₁.val - (m + 2)) = slotIdxOfList rest (j₂.val - (m + 2))) := by
      intro j₁ j₂
      by_cases h1m : j₁.val < m + 2 <;> by_cases h2m : j₂.val < m + 2
      · simp [slotIdxOfList, h1m, h2m]
      · simp only [slotIdxOfList, if_pos h1m, if_neg h2m]
        constructor
        · intro h; omega
        · rintro (⟨_, h⟩ | ⟨h, _, _⟩) <;> omega
      · simp only [slotIdxOfList, if_neg h1m, if_pos h2m]
        constructor
        · intro h; omega
        · rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> omega
      · simp [slotIdxOfList, h1m, h2m, not_lt.mp h1m, not_lt.mp h2m]
    unfold pureABlockWickSum
    have hsplit_sum :
        ((replicaPairings (List.finRange L)).attach.map fun p =>
          if noIntraBlockList (1 :: (m + 1) :: rest) p then crW p else 0).sum =
        ((replicaPairings (List.finRange L)).attach.map fun p =>
          if noIntraBlockList (1 :: (m + 1) :: rest) p ∧ m + 2 ≤ (pairPartner p z0).val then
            crW p
          else 0).sum +
        ((replicaPairings (List.finRange L)).attach.map fun p =>
          if noIntraBlockList (1 :: (m + 1) :: rest) p ∧ (pairPartner p z0).val < m + 2 then
            crW p
          else 0).sum := by
      rw [← list_sum_map_add]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      by_cases h1 : noIntraBlockList (1 :: (m + 1) :: rest) p
      · by_cases h2 : m + 2 ≤ (pairPartner p z0).val
        · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (by omega), add_zero]
        · rw [if_pos h1, if_neg (by simp [h2]), if_pos ⟨h1, by omega⟩, zero_add]
      · simp [h1]
    change ((replicaPairings (List.finRange L)).attach.map fun p =>
      if noIntraBlockList (1 :: (m + 1) :: rest) p then crW p else 0).sum = _
    rw [hsplit_sum]
    congr 1
    · -- Part A: `noIntraBlockList (1 :: (m+1) :: rest) p ∧ m + 2 ≤ (pairPartner p z0).val`
      -- is IDENTICAL to `noIntraBlockList ((m + 2) :: rest) p`!
      symm
      refine castPairing_sum hsum_eq.symm _ _ fun p => ?_
      set p' : SynchronizedPairing L := castPairing hsum_eq.symm p
      have hiff : noIntraBlockList ((m + 2) :: rest) p ↔
          (noIntraBlockList (1 :: (m + 1) :: rest) p' ∧ m + 2 ≤ (pairPartner p' z0).val) := by
        constructor
        · intro hno2
          refine ⟨?_, ?_⟩
          · intro e he heq
            have he' : (e.1.cast hsum_eq, e.2.cast hsum_eq) ∈ p.val :=
              (castPairing_val_mem hsum_eq.symm p e).mp he
            have hne := hno2 _ he'
            rw [hslot_cmp] at heq
            apply hne
            rw [hslot_cmp2]
            rcases heq with ⟨h1, h2⟩ | ⟨_, h1, _, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
            · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
            · exact Or.inr ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
          · have hlt0 : z0 < pairPartner p' z0 :=
              lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) (pairPartner_ne p' z0).symm
            have hmem0 : (z0, pairPartner p' z0) ∈ p'.val :=
              (mem_pairing_iff_pairPartner p' z0 (pairPartner p' z0)).mpr ⟨hlt0, rfl⟩
            have hmem0' := (castPairing_val_mem hsum_eq.symm p _).mp hmem0
            have hne := hno2 _ hmem0'
            by_contra hlt
            apply hne
            rw [hslot_cmp2]
            exact Or.inl ⟨by simp [z0], by simp; omega⟩
        · rintro ⟨hno1, hge⟩ e he heq
          have he' : (e.1.cast hsum_eq.symm, e.2.cast hsum_eq.symm) ∈ p'.val := by
            rw [castPairing_val_mem]; simpa using he
          have hlt := mem_pairing_lt p he
          rw [hslot_cmp2] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · by_cases he10 : e.1.val = 0
            · have hz : e.1.cast hsum_eq.symm = z0 := Fin.ext (by simpa [z0] using he10)
              rw [hz] at he'
              have hpar : pairPartner p' z0 = e.2.cast hsum_eq.symm :=
                ((mem_pairing_iff_pairPartner p' _ _).mp he').2
              rw [hpar] at hge
              simp only [Fin.val_cast] at hge
              omega
            · exact hno1 _ he' ((hslot_cmp _ _).mpr (Or.inr (Or.inl ⟨by simp; omega, by simpa using h1,
                by simp; omega, by simpa using h2⟩)))
          · exact hno1 _ he' ((hslot_cmp _ _).mpr (Or.inr (Or.inr ⟨by simpa using h1, by simpa using h2,
              by simpa using h3⟩)))
      rw [hiff]
      split_ifs
      · exact castPairing_crW q hsum_eq.symm p
      · rfl
    · -- Part B: `pairPartner p z0 = ⟨j.val + 1, _⟩` for `j : Fin (m + 1)`, using `pairPartnerEquiv`!
      have hby_j : ((replicaPairings (List.finRange L)).attach.map fun p =>
            if noIntraBlockList (1 :: (m + 1) :: rest) p ∧ (pairPartner p z0).val < m + 2 then
              crW p
            else 0).sum =
          ∑ j : Fin (m + 1),
            ((replicaPairings (List.finRange L)).attach.map fun p =>
              if noIntraBlockList (1 :: (m + 1) :: rest) p ∧ (pairPartner p z0).val = j.val + 1 then
                crW p
              else 0).sum := by
        rw [list_sum_map_fintype]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        by_cases hcond : noIntraBlockList (1 :: (m + 1) :: rest) p ∧ (pairPartner p z0).val < m + 2
        · rw [if_pos hcond]
          have hne0 : (pairPartner p z0).val ≠ 0 := fun h =>
            pairPartner_ne p z0 (Fin.ext (by simpa [z0] using h))
          let j0 : Fin (m + 1) := ⟨(pairPartner p z0).val - 1, by omega⟩
          rw [Finset.sum_eq_single j0]
          · rw [if_pos ⟨hcond.1, by dsimp [j0]; omega⟩]
          · intro j _ hne
            rw [if_neg]
            rintro ⟨_, hj⟩
            exact hne (Fin.ext (by dsimp [j0]; omega))
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hcond]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]
          rintro ⟨h1, hj⟩
          exact hcond ⟨h1, by omega⟩
      rw [hby_j, qInt, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      let M := (m :: rest).sum
      have hM : M + 2 = L := by simp [M, L]; omega
      have hjM : j.val ≤ M := by have := j.isLt; simp [M]; omega
      let jPos : Fin L := ⟨j.val + 1, by omega⟩
      let embFn : Fin M → Fin L := fun i =>
        if i.val < j.val then ⟨i.val + 1, by omega⟩ else ⟨i.val + 2, by omega⟩
      have hemb_mono : StrictMono embFn := by
        intro a b hab
        dsimp only [embFn]
        split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
      let emb : Fin M ↪o Fin L := OrderEmbedding.ofStrictMono embFn hemb_mono
      -- Partial inverse of `emb` on `x ≠ z0, x ≠ jPos`:
      let projFn (x : Fin L) (hx0 : x ≠ z0) (hxj : x ≠ jPos) : Fin M :=
        if hxlt_j : x.val < j.val + 1 then
          ⟨x.val - 1, by
            have h1 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
            omega⟩
        else
          ⟨x.val - 2, by
            have hxlt : x.val < M + 2 := by have := x.isLt; omega
            have h2 : x.val ≠ j.val + 1 := fun h => hxj (Fin.ext h)
            omega⟩
      have hemb_proj : ∀ (x : Fin L) (hx0 : x ≠ z0) (hxj : x ≠ jPos), emb (projFn x hx0 hxj) = x := by
        intro x hx0 hxj
        have h1 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        have h2 : x.val ≠ j.val + 1 := fun h => hxj (Fin.ext h)
        change embFn (projFn x hx0 hxj) = x
        dsimp only [embFn, projFn]
        split_ifs <;> apply Fin.ext <;> dsimp only at * <;> omega
      have hemb_ne_z0 : ∀ i : Fin M, emb i ≠ z0 := fun i h => by
        have hv : (embFn i).val = 0 := congrArg Fin.val h
        dsimp only [embFn] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hemb_ne_jPos : ∀ i : Fin M, emb i ≠ jPos := fun i h => by
        have hv : (embFn i).val = j.val + 1 := congrArg Fin.val h
        dsimp only [embFn] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      -- Lift `p' : SynchronizedPairing M` to `SynchronizedPairing L` via `pairPartnerEquiv`!
      let liftInv (p' : SynchronizedPairing M) : FpfInvolution L :=
        ⟨fun x =>
          if hx0 : x = z0 then jPos
          else if hxj : x = jPos then z0
          else emb (pairPartner p' (projFn x hx0 hxj)),
         by
          intro x
          by_cases hx0 : x = z0
          · subst hx0; simp [show jPos ≠ z0 from fun h => by have := congrArg Fin.val h; simp [jPos, z0] at this]
          · by_cases hxj : x = jPos
            · subst hxj; simp
            · simp only [dif_neg hx0, dif_neg hxj, dif_neg (hemb_ne_z0 _), dif_neg (hemb_ne_jPos _)]
              have hproj : projFn (emb (pairPartner p' (projFn x hx0 hxj)))
                  (hemb_ne_z0 _) (hemb_ne_jPos _) = pairPartner p' (projFn x hx0 hxj) :=
                emb.injective (hemb_proj _ (hemb_ne_z0 _) (hemb_ne_jPos _))
              rw [hproj, pairPartner_involutive, hemb_proj x hx0 hxj],
         by
          intro x
          by_cases hx0 : x = z0
          · subst hx0; exact fun h => by have := congrArg Fin.val h; simp [jPos, z0] at this
          · by_cases hxj : x = jPos
            · subst hxj; simp only [dif_neg hx0]; exact fun h => by have := congrArg Fin.val h; simp [jPos, z0] at this
            · simp only [dif_neg hx0, dif_neg hxj]
              intro heq
              have h1 := hemb_proj x hx0 hxj
              exact pairPartner_ne p' _ (emb.injective (heq.trans h1.symm))⟩
      let liftPair (p' : SynchronizedPairing M) : SynchronizedPairing L :=
        (pairPartnerEquiv L).symm (liftInv p')
      have hlift_partner_z0 : ∀ p', pairPartner (liftPair p') z0 = jPos := fun p' => by
        have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv L).apply_symm_apply (liftInv p'))) z0
        change pairPartner (liftPair p') z0 = (liftInv p').val z0 at h
        rw [h]; simp [liftInv]
      have hlift_partner_emb : ∀ p' (i : Fin M), pairPartner (liftPair p') (emb i) = emb (pairPartner p' i) := by
        intro p' i
        have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv L).apply_symm_apply (liftInv p'))) (emb i)
        change pairPartner (liftPair p') (emb i) = (liftInv p').val (emb i) at h
        rw [h]; dsimp only [liftInv]
        rw [dif_neg (hemb_ne_z0 i), dif_neg (hemb_ne_jPos i)]
        congr 2
        exact emb.injective (hemb_proj (emb i) (hemb_ne_z0 i) (hemb_ne_jPos i))
      have hlift_inj : Function.Injective liftPair := by
        intro p₁ p₂ heq
        apply (pairPartnerEquiv M).injective
        apply Subtype.ext; funext i
        change pairPartner p₁ i = pairPartner p₂ i
        apply emb.injective
        rw [← hlift_partner_emb p₁ i, ← hlift_partner_emb p₂ i, heq]
      have hlift_surj : ∀ p : SynchronizedPairing L, (pairPartner p z0).val = j.val + 1 →
          ∃ p' : SynchronizedPairing M, liftPair p' = p := by
        intro p hpj
        have hpz : pairPartner p z0 = jPos := Fin.ext hpj
        have hpj' : pairPartner p jPos = z0 := by rw [← hpz, pairPartner_involutive]
        have himg_ne0 : ∀ i : Fin M, pairPartner p (emb i) ≠ z0 := fun i h =>
          hemb_ne_jPos i (by rw [← pairPartner_involutive p (emb i), h, hpz])
        have himg_nej : ∀ i : Fin M, pairPartner p (emb i) ≠ jPos := fun i h =>
          hemb_ne_z0 i (by rw [← pairPartner_involutive p (emb i), h, hpj'])
        let f' : FpfInvolution M :=
          ⟨fun i => projFn (pairPartner p (emb i)) (himg_ne0 i) (himg_nej i),
           fun i => emb.injective (by
             dsimp only
             rw [hemb_proj _ (himg_ne0 _) (himg_nej _), hemb_proj _ (himg_ne0 i) (himg_nej i),
               pairPartner_involutive]),
           fun i h => pairPartner_ne p (emb i) (by
             have h' := congrArg emb h; dsimp only at h'
             rwa [hemb_proj _ (himg_ne0 i) (himg_nej i)] at h')⟩
        refine ⟨(pairPartnerEquiv M).symm f', ?_⟩
        apply (pairPartnerEquiv L).injective
        apply Subtype.ext; funext x
        have h1 := congrFun (congrArg Subtype.val ((pairPartnerEquiv L).apply_symm_apply (liftInv ((pairPartnerEquiv M).symm f')))) x
        change pairPartner (liftPair ((pairPartnerEquiv M).symm f')) x = (liftInv ((pairPartnerEquiv M).symm f')).val x at h1
        change pairPartner (liftPair ((pairPartnerEquiv M).symm f')) x = pairPartner p x
        rw [h1]; dsimp only [liftInv]
        by_cases hx0 : x = z0
        · rw [dif_pos hx0, hx0, hpz]
        · by_cases hxj : x = jPos
          · rw [dif_neg hx0, dif_pos hxj, hxj, hpj']
          · rw [dif_neg hx0, dif_neg hxj]
            have hf' := congrFun (congrArg Subtype.val ((pairPartnerEquiv M).apply_symm_apply f')) (projFn x hx0 hxj)
            change pairPartner ((pairPartnerEquiv M).symm f') (projFn x hx0 hxj) = f'.val (projFn x hx0 hxj) at hf'
            rw [hf']; dsimp only [f']
            rw [hemb_proj _ (himg_ne0 _) (himg_nej _), hemb_proj x hx0 hxj]
      -- Characterize pairs of `liftPair p'` as `(z0, jPos)` together with `fEmb '' p'.val.toFinset`!
      let e0 : Fin L × Fin L := (z0, jPos)
      let fEmb : Fin M × Fin M → Fin L × Fin L := fun pr => (emb pr.1, emb pr.2)
      have hfEmb_inj : Function.Injective fEmb := fun a b h =>
        Prod.ext (emb.injective (congrArg Prod.fst h)) (emb.injective (congrArg Prod.snd h))
      have hS_eq : ∀ p', (liftPair p').val.toFinset = insert e0 (p'.val.toFinset.image fEmb) := by
        intro p'; ext pr; rcases pr with ⟨a, b⟩
        simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_image, mem_pairing_iff_pairPartner]
        constructor
        · rintro ⟨hlt, hpar⟩
          by_cases h10 : a = z0
          · left; exact Prod.ext h10 (by rw [← hpar, h10, hlift_partner_z0])
          · right
            have h1j : a ≠ jPos := by
              intro h; rw [h] at hpar
              have : pairPartner (liftPair p') jPos = z0 := by rw [← hlift_partner_z0 p', pairPartner_involutive]
              rw [this] at hpar; exact not_lt.mpr (Fin.mk_le_mk.mpr (Nat.zero_le a.val)) (hpar ▸ hlt)
            have h20 : b ≠ z0 := fun h => not_lt.mpr (Fin.mk_le_mk.mpr (Nat.zero_le a.val)) (h ▸ hlt)
            have h2j : b ≠ jPos := fun h => h10 (by rw [← pairPartner_involutive (liftPair p') a, hpar, h, ← hlift_partner_z0 p', pairPartner_involutive])
            let i₁ := projFn a h10 h1j
            let i₂ := projFn b h20 h2j
            refine ⟨(i₁, i₂), (mem_pairing_iff_pairPartner p' i₁ i₂).mpr ⟨?_, ?_⟩,
              Prod.ext (hemb_proj a h10 h1j) (hemb_proj b h20 h2j)⟩
            · exact emb.strictMono.lt_iff_lt.mp (by rw [hemb_proj a h10 h1j, hemb_proj b h20 h2j]; exact hlt)
            · apply emb.injective
              rw [← hlift_partner_emb, hemb_proj a h10 h1j, hemb_proj b h20 h2j]; exact hpar
        · rintro (he0 | ⟨e, he_mem, heq⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he0
            exact ⟨Fin.mk_lt_mk.mpr (Nat.succ_pos j.val), hlift_partner_z0 p'⟩
          · obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner p' e.1 e.2).mp he_mem
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨emb.strictMono hlt, by rw [hlift_partner_emb, hpar]⟩
      have hlift_noIntra : ∀ p' : SynchronizedPairing M,
          noIntraBlockList (1 :: (m + 1) :: rest) (liftPair p') ↔ noIntraBlockList (m :: rest) p' := by
        intro p'
        have hslotM : ∀ a b : Fin M,
            slotIdxOfList (m :: rest) a.val = slotIdxOfList (m :: rest) b.val ↔
            slotIdxOfList (1 :: (m + 1) :: rest) (emb a).val = slotIdxOfList (1 :: (m + 1) :: rest) (emb b).val := by
          intro a b
          rw [hslot_cmp]
          have ha_emb : (emb a).val = if a.val < j.val then a.val + 1 else a.val + 2 := by
            change (embFn a).val = _; dsimp only [embFn]; split_ifs <;> rfl
          have hb_emb : (emb b).val = if b.val < j.val then b.val + 1 else b.val + 2 := by
            change (embFn b).val = _; dsimp only [embFn]; split_ifs <;> rfl
          have ha_lt : (emb a).val < m + 2 ↔ a.val < m := by rw [ha_emb]; split_ifs <;> omega
          have hb_lt : (emb b).val < m + 2 ↔ b.val < m := by rw [hb_emb]; split_ifs <;> omega
          have ha_pos : 1 ≤ (emb a).val := by rw [ha_emb]; split_ifs <;> omega
          have hb_pos : 1 ≤ (emb b).val := by rw [hb_emb]; split_ifs <;> omega
          have ha_sub : m ≤ a.val → (emb a).val - (m + 2) = a.val - m := fun h => by
            rw [ha_emb, if_neg (by omega)]; omega
          have hb_sub : m ≤ b.val → (emb b).val - (m + 2) = b.val - m := fun h => by
            rw [hb_emb, if_neg (by omega)]; omega
          by_cases ham : a.val < m <;> by_cases hbm : b.val < m
          · simp [slotIdxOfList, ham, hbm, ha_lt.mpr ham, hb_lt.mpr hbm, ha_pos, hb_pos]
          · simp only [slotIdxOfList, if_pos ham, if_neg hbm,
              show (emb a).val ≠ 0 by omega, show (emb b).val ≠ 0 by omega, false_or,
              ha_lt.mpr ham, mt hb_lt.mp hbm, and_false]
            constructor
            · intro h; omega
            · rintro ⟨h, _, _⟩; have := ha_lt.mpr ham; omega
          · simp only [slotIdxOfList, if_neg ham, if_pos hbm,
              show (emb a).val ≠ 0 by omega, show (emb b).val ≠ 0 by omega, false_and, false_or,
              mt ha_lt.mp ham, hb_lt.mpr hbm, and_false]
            constructor
            · intro h; omega
            · rintro ⟨_, h, _⟩; have := hb_lt.mpr hbm; omega
          · simp only [slotIdxOfList, ham, hbm, ↓reduceIte, add_right_inj,
              show (emb a).val ≠ 0 by omega, show (emb b).val ≠ 0 by omega, false_or,
              mt ha_lt.mp ham, mt hb_lt.mp hbm, and_false, not_lt.mp (mt ha_lt.mp ham),
              not_lt.mp (mt hb_lt.mp hbm), true_and, ha_sub (not_lt.mp ham), hb_sub (not_lt.mp hbm)]
        constructor
        · intro hnoL e he
          have he' : fEmb e ∈ (liftPair p').val := by
            rw [← List.mem_toFinset, hS_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩)
          exact mt (hslotM e.1 e.2).mp (hnoL _ he')
        · intro hnoM e he
          have he' : e ∈ insert e0 (p'.val.toFinset.image fEmb) := hS_eq p' ▸ List.mem_toFinset.mpr he
          rcases Finset.mem_insert.mp he' with rfl | he''
          · intro heq; rw [hslot_cmp] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
            · simp [e0, jPos] at h2
            · simp [e0, z0] at h1
            · simp [e0, z0] at h1
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he''
            exact mt (hslotM e₀.1 e₀.2).mpr (hnoM e₀ (List.mem_toFinset.mp he₀))
      have hlift_crW : ∀ p' : SynchronizedPairing M, noIntraBlockList (m :: rest) p' →
          crW (liftPair p') = q ^ j.val * crW p' := by
        intro p' hnoM
        have he0_not : e0 ∉ p'.val.toFinset.image fEmb := by
          intro hm
          obtain ⟨pr, _, hpr⟩ := Finset.mem_image.mp hm
          exact hemb_ne_z0 pr.1 (congrArg Prod.fst hpr)
        have hcr_self : ¬ replicaOrientedCrossing e0 e0 := by
          unfold replicaOrientedCrossing; omega
        have hcr_right : ∀ pr : Fin M × Fin M, ¬ replicaOrientedCrossing (fEmb pr) e0 := by
          intro pr; unfold replicaOrientedCrossing fEmb e0 z0
          rintro ⟨h1, _, _⟩; exact Nat.not_lt_zero _ h1
        have hcr_emb : ∀ pr₁ pr₂ : Fin M × Fin M,
            replicaOrientedCrossing (fEmb pr₁) (fEmb pr₂) ↔ replicaOrientedCrossing pr₁ pr₂ := by
          intro pr₁ pr₂; unfold replicaOrientedCrossing fEmb
          simp only [emb.strictMono.lt_iff_lt]
        have hcr_e0 : ∀ pr ∈ p'.val, replicaOrientedCrossing e0 (fEmb pr) ↔ pr.1.val < j.val := by
          intro pr hpr
          have hlt := mem_pairing_lt p' hpr
          have hge_m : pr.1.val < j.val → m ≤ pr.2.val := by
            intro h1
            by_contra h2
            apply hnoM pr hpr
            simp [slotIdxOfList, show pr.1.val < m by omega, show pr.2.val < m by omega]
          unfold replicaOrientedCrossing e0 fEmb z0 jPos
          change (0 < (embFn pr.1).val ∧ (embFn pr.1).val < j.val + 1 ∧ j.val + 1 < (embFn pr.2).val) ↔ pr.1.val < j.val
          dsimp only [embFn]
          constructor
          · rintro ⟨_, h2, _⟩
            by_contra hge
            rw [if_neg hge] at h2
            dsimp only at h2
            omega
          · intro h1
            have h2 := hge_m h1
            rw [if_pos h1, if_neg (by omega)]
            dsimp only
            omega
        have hcount : (p'.val.toFinset.filter fun pr => pr.1.val < j.val).card = j.val := by
          have hbij : (p'.val.toFinset.filter fun pr => pr.1.val < j.val).card = (Finset.range j.val).card := by
            refine Finset.card_bij (fun pr _ => pr.1.val) ?_ ?_ ?_
            · intro pr hpr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hpr).2
            · intro pr₁ hpr₁ pr₂ hpr₂ hfst
              have hm₁ := List.mem_toFinset.mp (Finset.mem_filter.mp hpr₁).1
              have hm₂ := List.mem_toFinset.mp (Finset.mem_filter.mp hpr₂).1
              have h1eq : pr₁.1 = pr₂.1 := Fin.ext hfst
              have hp₁ := ((mem_pairing_iff_pairPartner p' _ _).mp hm₁).2
              have hp₂ := ((mem_pairing_iff_pairPartner p' _ _).mp hm₂).2
              exact Prod.ext h1eq (hp₁.symm.trans (h1eq ▸ hp₂))
            · intro i hi
              have hi_lt : i < j.val := Finset.mem_range.mp hi
              have hiM : i < M := by omega
              let fi : Fin M := ⟨i, hiM⟩
              obtain ⟨pr, hpr_mem, hpr_ep⟩ := exists_mem_pairing_of_fin p' fi
              have hlt := mem_pairing_lt p' hpr_mem
              have h1eq : pr.1 = fi := by
                rcases hpr_ep with h | h
                · exact h
                · exfalso
                  apply hnoM pr hpr_mem
                  have h1m : pr.1.val < m := by
                    have hltv : pr.1.val < pr.2.val := hlt
                    rw [h] at hltv; dsimp only [fi] at hltv; omega
                  have h2m : pr.2.val < m := by rw [h]; dsimp only [fi]; omega
                  simp [slotIdxOfList, h1m, h2m]
              exact ⟨pr, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpr_mem, h1eq ▸ hi_lt⟩,
                congrArg Fin.val h1eq⟩
          rwa [Finset.card_range] at hbij
        dsimp only [crW]
        rw [hS_eq p', Finset.prod_insert he0_not]
        have houter : (∏ f ∈ insert e0 (p'.val.toFinset.image fEmb),
            if replicaOrientedCrossing e0 f then q else 1) = q ^ j.val := by
          rw [Finset.prod_insert he0_not, if_neg hcr_self, one_mul,
            Finset.prod_image (fun _ _ _ _ h => hfEmb_inj h)]
          have hcongr : (∏ pr ∈ p'.val.toFinset, if replicaOrientedCrossing e0 (fEmb pr) then q else 1) =
              ∏ pr ∈ p'.val.toFinset, if pr.1.val < j.val then q else 1 :=
            Finset.prod_congr rfl fun pr hpr => if_congr (hcr_e0 pr (List.mem_toFinset.mp hpr)) rfl rfl
          rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcount]
        rw [houter]
        congr 1
        rw [Finset.prod_image (fun _ _ _ _ h => hfEmb_inj h)]
        refine Finset.prod_congr rfl fun pr₁ _ => ?_
        rw [Finset.prod_insert he0_not, if_neg (hcr_right pr₁), one_mul,
          Finset.prod_image (fun _ _ _ _ h => hfEmb_inj h)]
        refine Finset.prod_congr rfl fun pr₂ _ => ?_
        exact if_congr (hcr_emb pr₁ pr₂) rfl rfl
      have hndL : (replicaPairings (List.finRange L)).Nodup :=
        replica_pairings_nodup _ (List.nodup_finRange L)
      have hndM : (replicaPairings (List.finRange M)).Nodup :=
        replica_pairings_nodup _ (List.nodup_finRange M)
      have hsumL := List.sum_toFinset
        (f := fun p => if noIntraBlockList (1 :: (m + 1) :: rest) p ∧ (pairPartner p z0).val = j.val + 1 then crW p else 0)
        (List.nodup_attach.mpr hndL)
      have hsumM := List.sum_toFinset
        (f := fun p' => if noIntraBlockList (m :: rest) p' then crW p' else 0)
        (List.nodup_attach.mpr hndM)
      have hgoal_eq :
          ((replicaPairings (List.finRange ((m + 1 - 1) :: rest).sum)).attach.map fun p =>
            if noIntraBlockList ((m + 1 - 1) :: rest) p then
              ∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset, if replicaOrientedCrossing e f then q else 1
            else 0).sum =
          ((replicaPairings (List.finRange M)).attach.map fun p' =>
            if noIntraBlockList (m :: rest) p' then crW p' else 0).sum := rfl
      rw [hgoal_eq, ← hsumL, ← hsumM, Finset.mul_sum]
      rw [← Finset.sum_filter_of_ne (p := fun p => (pairPartner p z0).val = j.val + 1)
        (fun p _ hne => by by_contra hc; exact hne (by simp [hc]))]
      symm
      refine Finset.sum_bij (fun p' _ => liftPair p') ?_ ?_ ?_ ?_
      · intro p' _
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_attach _ _), ?_⟩
        rw [hlift_partner_z0]
      · intro p₁ _ p₂ _ h; exact hlift_inj h
      · intro p hp
        obtain ⟨p', hp'⟩ := hlift_surj p (Finset.mem_filter.mp hp).2
        exact ⟨p', List.mem_toFinset.mpr (List.mem_attach _ _), hp'⟩
      · intro p' _
        rw [hlift_partner_z0, hlift_noIntra]
        by_cases hnoM : noIntraBlockList (m :: rest) p'
        · rw [if_pos hnoM, if_pos ⟨hnoM, rfl⟩, hlift_crW p' hnoM]
        · rw [if_neg hnoM, if_neg (by simp [hnoM]), mul_zero]

/-- Cyclic invariance of `pureABlockWickSum` for moving a singleton `1`-block from the front to the back:
`pureABlockWickSum q (1 :: rest) = pureABlockWickSum q (rest ++ [1])`! -/
theorem pureABlockWickSum_cyclic_one (q : ℝ) (rest : List ℕ) :
    pureABlockWickSum q (1 :: rest) = pureABlockWickSum q (rest ++ [1]) := by
  classical
  let M := rest.sum
  have hL1 : (1 :: rest).sum = M + 1 := by simp [M]; omega
  have hL2 : (rest ++ [1]).sum = M + 1 := by simp [M]
  let rotFn : Fin (M + 1) → Fin (M + 1) := fun i =>
    if h : i.val = 0 then ⟨M, Nat.lt_succ_self M⟩ else ⟨i.val - 1, by omega⟩
  let rotInv : Fin (M + 1) → Fin (M + 1) := fun i =>
    if h : i.val = M then ⟨0, Nat.succ_pos M⟩ else ⟨i.val + 1, by omega⟩
  let rot : Fin (M + 1) ≃ Fin (M + 1) :=
    { toFun := rotFn
      invFun := rotInv
      left_inv := fun i => by
        dsimp only [rotFn, rotInv]
        by_cases h0 : i.val = 0
        · rw [dif_pos h0, dif_pos rfl]; exact Fin.ext h0.symm
        · rw [dif_neg h0, dif_neg (by show i.val - 1 ≠ M; omega)]
          exact Fin.ext (by simp; omega)
      right_inv := fun i => by
        dsimp only [rotFn, rotInv]
        by_cases hM : i.val = M
        · rw [dif_pos hM, dif_pos rfl]; exact Fin.ext hM.symm
        · rw [dif_neg hM, dif_neg (by show i.val + 1 ≠ 0; omega)]
          exact Fin.ext (by simp) }
  let σ : Fin (1 :: rest).sum ≃ Fin (rest ++ [1]).sum :=
    (finCongr hL1).trans (rot.trans (finCongr hL2.symm))
  let conjFpf : FpfInvolution (1 :: rest).sum ≃ FpfInvolution (rest ++ [1]).sum :=
    { toFun := fun f =>
        ⟨fun y => σ (f.val (σ.symm y)),
         fun y => by simp [f.property.1],
         fun y h => f.property.2 (σ.symm y) (σ.injective (by simpa using h))⟩
      invFun := fun g =>
        ⟨fun x => σ.symm (g.val (σ x)),
         fun x => by simp [g.property.1],
         fun x h => g.property.2 (σ x) (σ.symm.injective (by simpa using h))⟩
      left_inv := fun f => Subtype.ext (funext fun x => by simp)
      right_inv := fun g => Subtype.ext (funext fun y => by simp) }
  let Φ : SynchronizedPairing (1 :: rest).sum ≃ SynchronizedPairing (rest ++ [1]).sum :=
    (pairPartnerEquiv _).trans (conjFpf.trans (pairPartnerEquiv _).symm)
  have hΦ_partner : ∀ p x, pairPartner (Φ p) (σ x) = σ (pairPartner p x) := by
    intro p x
    have h1 : (pairPartnerEquiv _ (Φ p)).val = (conjFpf (pairPartnerEquiv _ p)).val := by
      simp [Φ]
    have h2 := congrFun h1 (σ x)
    simpa [pairPartnerEquiv_apply, conjFpf] using h2
  have hσ_val : ∀ x : Fin (1 :: rest).sum, (σ x).val = if x.val = 0 then M else x.val - 1 := by
    intro x
    change (rotFn (x.cast hL1)).val = _
    dsimp only [rotFn]
    by_cases h0 : x.val = 0
    · rw [dif_pos (by simp [h0]), if_pos h0]
    · rw [dif_neg (by simp [h0]), if_neg h0]; simp
  have hslot_append_one : ∀ (u : List ℕ) (k : ℕ), k < u.sum + 1 →
      slotIdxOfList (u ++ [1]) k = if k < u.sum then slotIdxOfList u k else u.length := by
    intro u
    induction u with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [slotIdxOfList]
    | cons c cs ihc =>
      intro k hk
      by_cases hkc : k < c
      · simp [slotIdxOfList, hkc, show k < c + cs.sum by omega]
      · simp only [List.cons_append, slotIdxOfList, hkc, ↓reduceIte, List.sum_cons, List.length_cons]
        rw [ihc (k - c) (by simp at hk; omega)]
        by_cases hsum : k < c + cs.sum
        · rw [if_pos (by omega), if_pos hsum]
        · rw [if_neg (by omega), if_neg hsum]; omega
  have hslot_σ : ∀ a b : Fin (1 :: rest).sum,
      slotIdxOfList (1 :: rest) a.val = slotIdxOfList (1 :: rest) b.val ↔
      slotIdxOfList (rest ++ [1]) (σ a).val = slotIdxOfList (rest ++ [1]) (σ b).val := by
    intro a b
    have hslot_lt_len : ∀ (u : List ℕ) (k : ℕ), k < u.sum → slotIdxOfList u k < u.length := by
      intro u; induction u with
      | nil => intro k hk; simp at hk
      | cons c cs ihc =>
        intro k hk; simp only [slotIdxOfList, List.length_cons]
        split_ifs with h1
        · omega
        · have := ihc (k - c) (by simp at hk; omega); omega
    have ha_bd : (σ a).val < rest.sum + 1 := by have := (σ a).isLt; omega
    have hb_bd : (σ b).val < rest.sum + 1 := by have := (σ b).isLt; omega
    rw [hslot_append_one rest (σ a).val ha_bd, hslot_append_one rest (σ b).val hb_bd, hσ_val a, hσ_val b]
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · simp [slotIdxOfList, ha0, hb0]
    · have hb_lt : b.val - 1 < rest.sum := by have := b.isLt; simp at this; omega
      have hlt_len := hslot_lt_len rest (b.val - 1) hb_lt
      rw [if_pos ha0, if_neg hb0, if_neg (show ¬ M < rest.sum by simp [M]), if_pos hb_lt]
      simp only [slotIdxOfList, ha0, show 0 < 1 by omega, show ¬ b.val < 1 by omega, ↓reduceIte]
      constructor <;> intro h <;> omega
    · have ha_lt : a.val - 1 < rest.sum := by have := a.isLt; simp at this; omega
      have hlt_len := hslot_lt_len rest (a.val - 1) ha_lt
      rw [if_neg ha0, if_pos hb0, if_pos ha_lt, if_neg (show ¬ M < rest.sum by simp [M])]
      simp only [slotIdxOfList, hb0, show ¬ a.val < 1 by omega, show 0 < 1 by omega, ↓reduceIte]
      constructor <;> intro h <;> omega
    · have ha_lt : a.val - 1 < rest.sum := by have := a.isLt; simp at this; omega
      have hb_lt : b.val - 1 < rest.sum := by have := b.isLt; simp at this; omega
      rw [if_neg ha0, if_neg hb0, if_pos ha_lt, if_pos hb_lt]
      simp [slotIdxOfList, show ¬ a.val < 1 by omega, show ¬ b.val < 1 by omega]
  have hΦ_noIntra : ∀ p, noIntraBlockList (1 :: rest) p ↔ noIntraBlockList (rest ++ [1]) (Φ p) := by
    intro p
    unfold noIntraBlockList
    constructor
    · intro h e he
      have hmem := (mem_pairing_iff_pairPartner (Φ p) e.1 e.2).mp he
      let x := σ.symm e.1
      let y := σ.symm e.2
      have hpx : pairPartner p x = y := by
        apply σ.injective
        rw [← hΦ_partner p x]
        simpa [x, y] using hmem.2
      have hxy_ne : x ≠ y := hpx ▸ (pairPartner_ne p x).symm
      rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
      · have h1 := h (x, y) ((mem_pairing_iff_pairPartner p x y).mpr ⟨hlt, hpx⟩)
        intro heq; exact h1 ((hslot_σ x y).mpr (by simpa [x, y] using heq))
      · have hpy : pairPartner p y = x := by rw [← hpx, pairPartner_involutive]
        have h1 := h (y, x) ((mem_pairing_iff_pairPartner p y x).mpr ⟨hgt, hpy⟩)
        intro heq; exact h1 ((hslot_σ y x).mpr (by simpa [x, y] using heq.symm))
    · intro h e he
      have hmem := (mem_pairing_iff_pairPartner p e.1 e.2).mp he
      have hpar : pairPartner (Φ p) (σ e.1) = σ e.2 := by rw [hΦ_partner, hmem.2]
      have hne : σ e.1 ≠ σ e.2 := hpar ▸ (pairPartner_ne (Φ p) (σ e.1)).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := h (σ e.1, σ e.2) ((mem_pairing_iff_pairPartner (Φ p) _ _).mpr ⟨hlt, hpar⟩)
        exact mt (hslot_σ e.1 e.2).mp h1
      · have hpar' : pairPartner (Φ p) (σ e.2) = σ e.1 := by rw [← hpar, pairPartner_involutive]
        have h1 := h (σ e.2, σ e.1) ((mem_pairing_iff_pairPartner (Φ p) _ _).mpr ⟨hgt, hpar'⟩)
        exact mt (fun h' => ((hslot_σ e.1 e.2).mp h').symm) h1
  have hΦ_crW : ∀ p : SynchronizedPairing (1 :: rest).sum,
      (∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset, if replicaOrientedCrossing e f then q else 1) =
      (∏ e ∈ (Φ p).val.toFinset, ∏ f ∈ (Φ p).val.toFinset, if replicaOrientedCrossing e f then q else 1) := by
    intro p
    let mapPair (e : Fin (1 :: rest).sum × Fin (1 :: rest).sum) :
        Fin (rest ++ [1]).sum × Fin (rest ++ [1]).sum :=
      if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)
    have hmap_mem : ∀ e ∈ p.val.toFinset, mapPair e ∈ (Φ p).val.toFinset := by
      intro e he
      rw [List.mem_toFinset, mem_pairing_iff_pairPartner] at he ⊢
      have hpar : pairPartner (Φ p) (σ e.1) = σ e.2 := by rw [hΦ_partner, he.2]
      have hne : σ e.1 ≠ σ e.2 := hpar ▸ (pairPartner_ne (Φ p) (σ e.1)).symm
      change (if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)).1 <
             (if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)).2 ∧
             pairPartner (Φ p) (if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)).1 =
             (if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)).2
      split_ifs with hlt
      · exact ⟨hlt, hpar⟩
      · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, by rw [← hpar, pairPartner_involutive]⟩
    have hmap_bij : (Φ p).val.toFinset = p.val.toFinset.image mapPair ∧
        Set.InjOn mapPair ↑p.val.toFinset := by
      refine ⟨?_, ?_⟩
      · ext pr
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · intro hpr
          have hmem := (mem_pairing_iff_pairPartner (Φ p) pr.1 pr.2).mp hpr
          let x := σ.symm pr.1
          let y := σ.symm pr.2
          have hpx : pairPartner p x = y := σ.injective (by rw [← hΦ_partner]; simpa [x, y] using hmem.2)
          rcases lt_or_gt_of_ne (hpx ▸ (pairPartner_ne p x).symm) with hlt | hgt
          · refine ⟨(x, y), (mem_pairing_iff_pairPartner p x y).mpr ⟨hlt, hpx⟩, ?_⟩
            dsimp only [mapPair]; simp [x, y, hmem.1]
          · refine ⟨(y, x), (mem_pairing_iff_pairPartner p y x).mpr
              ⟨hgt, by rw [← hpx, pairPartner_involutive]⟩, ?_⟩
            dsimp only [mapPair]; simp [x, y, not_lt.mpr hmem.1.le]
        · rintro ⟨e, he, rfl⟩
          exact List.mem_toFinset.mp (hmap_mem e (List.mem_toFinset.mpr he))
      · intro e₁ he₁ e₂ he₂ heq
        have hm₁ := (mem_pairing_iff_pairPartner p e₁.1 e₁.2).mp (List.mem_toFinset.mp he₁)
        have hm₂ := (mem_pairing_iff_pairPartner p e₂.1 e₂.2).mp (List.mem_toFinset.mp he₂)
        change (if σ e₁.1 < σ e₁.2 then (σ e₁.1, σ e₁.2) else (σ e₁.2, σ e₁.1)) =
               (if σ e₂.1 < σ e₂.2 then (σ e₂.1, σ e₂.2) else (σ e₂.2, σ e₂.1)) at heq
        split_ifs at heq
        · exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
        · have h1 : e₁.1 = e₂.2 := σ.injective (congrArg Prod.fst heq)
          have h2 : e₁.2 = e₂.1 := σ.injective (congrArg Prod.snd heq)
          exact absurd (hm₁.1.trans (h2 ▸ hm₂.1)) (by rw [h1]; exact lt_irrefl _)
        · have h1 : e₁.2 = e₂.1 := σ.injective (congrArg Prod.fst heq)
          have h2 : e₁.1 = e₂.2 := σ.injective (congrArg Prod.snd heq)
          exact absurd (hm₁.1.trans (h1 ▸ hm₂.1)) (by rw [h2]; exact lt_irrefl _)
        · exact Prod.ext (σ.injective (congrArg Prod.snd heq)) (σ.injective (congrArg Prod.fst heq))
    have hcr_undir : ∀ e ∈ p.val.toFinset, ∀ f ∈ p.val.toFinset,
        bChordCrosses (mapPair e) (mapPair f) ↔ bChordCrosses e f := by
      intro e he f hf
      have hme := (mem_pairing_iff_pairPartner p e.1 e.2).mp (List.mem_toFinset.mp he)
      have hmf := (mem_pairing_iff_pairPartner p f.1 f.2).mp (List.mem_toFinset.mp hf)
      have he1_lt : e.1.val < M + 1 := hL1 ▸ e.1.isLt
      have he2_lt : e.2.val < M + 1 := hL1 ▸ e.2.isLt
      have hf1_lt : f.1.val < M + 1 := hL1 ▸ f.1.isLt
      have hf2_lt : f.2.val < M + 1 := hL1 ▸ f.2.isLt
      have he_lt : e.1.val < e.2.val := hme.1
      have hf_lt : f.1.val < f.2.val := hmf.1
      have hσe1 := hσ_val e.1; have hσe2 := hσ_val e.2
      have hσf1 := hσ_val f.1; have hσf2 := hσ_val f.2
      unfold bChordCrosses replicaOrientedCrossing
      dsimp only [mapPair]
      by_cases h1 : σ e.1 < σ e.2 <;> by_cases h2 : σ f.1 < σ f.2 <;>
        simp only [h1, h2, ↓reduceIte, Fin.lt_def] <;>
        rw [Fin.lt_def, hσe1, hσe2] at h1 <;>
        rw [Fin.lt_def, hσf1, hσf2] at h2 <;>
        rw [hσe1, hσe2, hσf1, hσf2] <;>
        split_ifs at h1 h2 ⊢ <;> omega
    have hprod_eq : ∀ {N : ℕ} (S : Finset (Fin N × Fin N)),
        (∏ e ∈ S, ∏ f ∈ S, if replicaOrientedCrossing e f then q else 1) =
          q ^ ((S ×ˢ S).filter fun ef => replicaOrientedCrossing ef.1 ef.2).card := by
      intro N S
      rw [← Finset.prod_product', Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hprod_eq, hprod_eq]
    congr 1
    have htwo : ∀ {N : ℕ} (S : Finset (Fin N × Fin N)),
        2 * ((S ×ˢ S).filter fun ef => replicaOrientedCrossing ef.1 ef.2).card =
        ((S ×ˢ S).filter fun ef => bChordCrosses ef.1 ef.2).card := by
      intro N S
      let A := (S ×ˢ S).filter fun ef => replicaOrientedCrossing ef.1 ef.2
      let B := (S ×ˢ S).filter fun ef => replicaOrientedCrossing ef.2 ef.1
      have hdisj : Disjoint A B := by
        refine Finset.disjoint_filter.mpr fun ef _ h1 h2 => ?_
        unfold replicaOrientedCrossing at h1 h2; omega
      have hunion : A ∪ B = (S ×ˢ S).filter fun ef => bChordCrosses ef.1 ef.2 := by
        ext ef; simp [A, B, bChordCrosses]; tauto
      have hBcard : B.card = A.card := by
        refine Finset.card_bij (fun ef _ => (ef.2, ef.1)) ?_ ?_ ?_
        · intro ef hef; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hef ⊢
          exact ⟨⟨hef.1.2, hef.1.1⟩, hef.2⟩
        · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ef hef; refine ⟨(ef.2, ef.1), ?_, rfl⟩
          simp only [A, B, Finset.mem_filter, Finset.mem_product] at hef ⊢
          exact ⟨⟨hef.1.2, hef.1.1⟩, hef.2⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hBcard, two_mul]
    have hundir_eq :
        ((p.val.toFinset ×ˢ p.val.toFinset).filter fun ef => bChordCrosses ef.1 ef.2).card =
        (((Φ p).val.toFinset ×ˢ (Φ p).val.toFinset).filter fun ef => bChordCrosses ef.1 ef.2).card := by
      refine Finset.card_bij (fun ef _ => (mapPair ef.1, mapPair ef.2)) ?_ ?_ ?_
      · intro ef hef
        simp only [Finset.mem_filter, Finset.mem_product] at hef ⊢
        exact ⟨⟨hmap_mem _ hef.1.1, hmap_mem _ hef.1.2⟩,
          (hcr_undir _ hef.1.1 _ hef.1.2).mpr hef.2⟩
      · intro x hx y hy heq
        simp only [Finset.mem_filter, Finset.mem_product] at hx hy
        exact Prod.ext (hmap_bij.2 hx.1.1 hy.1.1 (congrArg Prod.fst heq))
          (hmap_bij.2 hx.1.2 hy.1.2 (congrArg Prod.snd heq))
      · intro ef hef
        simp only [Finset.mem_filter, Finset.mem_product] at hef
        have h1 := hmap_bij.1 ▸ hef.1.1
        have h2 := hmap_bij.1 ▸ hef.1.2
        obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, he₂, he₂_eq⟩ := Finset.mem_image.mp h2
        refine ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁, he₂⟩,
          (hcr_undir e₁ he₁ e₂ he₂).mp (he₁_eq ▸ he₂_eq ▸ hef.2)⟩, Prod.ext he₁_eq he₂_eq⟩
    have h1 := htwo p.val.toFinset
    have h2 := htwo (Φ p).val.toFinset
    omega
  unfold pureABlockWickSum
  have hnd1 := replica_pairings_nodup _ (List.nodup_finRange (1 :: rest).sum)
  have hnd2 := replica_pairings_nodup _ (List.nodup_finRange (rest ++ [1]).sum)
  rw [← List.sum_toFinset _ (List.nodup_attach.mpr hnd1),
      ← List.sum_toFinset _ (List.nodup_attach.mpr hnd2)]
  refine Finset.sum_bij (fun p _ => Φ p) ?_ ?_ ?_ ?_
  · intro p _; exact List.mem_toFinset.mpr (List.mem_attach _ _)
  · intro p₁ _ p₂ _ h; exact Φ.injective h
  · intro p' _; exact ⟨Φ.symm p', List.mem_toFinset.mpr (List.mem_attach _ _), Φ.apply_symm_apply p'⟩
  · intro p _
    rw [hΦ_noIntra p, hΦ_crW p]

/-- `genA` commutes with any product of `qHermiteAlg` elements (all are polynomials in `genA`). -/
private theorem genA_mul_qHermiteAlg_prod_comm (q : ℝ) (bs : List ℕ) :
    genA (c := 2) * (bs.map fun n => qHermiteAlg (c := 2) q n).prod =
      (bs.map fun n => qHermiteAlg (c := 2) q n).prod * genA (c := 2) := by
  have hcomm_one : ∀ n : ℕ, genA (c := 2) * qHermiteAlg (c := 2) q n =
      qHermiteAlg (c := 2) q n * genA (c := 2) := by
    intro n
    rw [← evalPolyA_qHermitePoly q n]
    have hX : evalPolyA (c := 2) Polynomial.X = genA := by simp [evalPolyA]
    rw [← hX]
    simp only [evalPolyA, ← map_mul, mul_comm Polynomial.X]
  induction bs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, hcomm_one a, mul_assoc, ih, ← mul_assoc]

/-- Exact block-Wick identity for arbitrary lists of `q`-Hermite polynomials:
`synchronizedTrace (nativeQ q) (∏_i qHermiteAlg q (bs i)) = pureABlockWickSum q bs`! -/
theorem synchronizedTrace_pureAProduct_eq_blockWick (q : ℝ) (bs : List ℕ) :
    synchronizedTrace (nativeQ q) ((bs.map fun n => qHermiteAlg (c := 2) q n).prod) =
      pureABlockWickSum q bs := by
  classical
  have hgen : ∀ (bs : List ℕ) (r : ℕ),
      synchronizedTrace (nativeQ q)
        ((bs.map fun n => qHermiteAlg (c := 2) q n).prod * genA ^ r) =
      pureABlockWickSum q (bs ++ List.replicate r 1) := by
    intro bs
    induction bs with
    | nil =>
      intro r
      simp only [List.map_nil, List.prod_nil, one_mul, List.nil_append]
      have hpow : genA (c := 2) ^ r = synchronizedPolynomialWord (List.replicate r (0 : Fin 2)) := by
        induction r with
        | zero => rfl
        | succ k ihk =>
          simp only [List.replicate_succ, synchronizedPolynomialWord, List.map_cons, List.prod_cons, pow_succ']
          rw [← synchronizedPolynomialWord, ihk]
      rw [hpow, synchronized_trace_word]
      unfold synchronizedMixedMoment pureABlockWickSum
      have hsum_r : (List.replicate r 1).sum = r := by simp
      have hlen_r : (List.replicate r (0 : Fin 2)).length = r := List.length_replicate
      have hslot1 : ∀ (m : ℕ) (j : ℕ), j < m → slotIdxOfList (List.replicate m 1) j = j := by
        intro m; induction m with
        | zero => intro j hj; omega
        | succ m' ihm =>
          intro j hj
          cases j with
          | zero => simp [List.replicate_succ, slotIdxOfList]
          | succ j' =>
            simp only [List.replicate_succ, slotIdxOfList, show ¬ j' + 1 < 1 by omega, ↓reduceIte]
            rw [show j' + 1 - 1 = j' by omega, ihm j' (by omega)]
            omega
      have heq_len : (List.replicate r (0 : Fin 2)).length = (List.replicate r 1).sum :=
        hlen_r.trans hsum_r.symm
      refine castPairing_sum heq_len _ _ fun p => ?_
      have hm_all : synchronizedPairMatches p (List.replicate r (0 : Fin 2)).get := by
        rw [synchronized_pair_matches_iff]; intro i; simp
      have hno_all : noIntraBlockList (List.replicate r 1) (castPairing heq_len p) := by
        intro e he
        have he' := (castPairing_val_mem heq_len p e).mp he
        have hlt := mem_pairing_lt p he'
        have h1 : e.1.val < r := by have := e.1.isLt; omega
        have h2 : e.2.val < r := by have := e.2.isLt; omega
        rw [hslot1 r e.1.val h1, hslot1 r e.2.val h2]
        have hlt_val : e.1.val < e.2.val := hlt
        exact ne_of_lt hlt_val
      rw [if_pos hm_all, if_pos hno_all, synchronized_crossing_product_endpoints]
      have hcr_cast : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (p₀ : SynchronizedPairing m₁),
          (∏ e ∈ p₀.val.toFinset, ∏ f ∈ p₀.val.toFinset, if replicaOrientedCrossing e f then q else 1) =
          (∏ e ∈ (castPairing h p₀).val.toFinset, ∏ f ∈ (castPairing h p₀).val.toFinset,
            if replicaOrientedCrossing e f then q else 1) := by
        intro m₁ m₂ h p₀; subst h; rfl
      rw [← hcr_cast _ _ heq_len p]
      refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun f _ => ?_
      split_ifs
      · simp [nativeQ]
      · rfl
    | cons n rest ih =>
      intro r
      induction n using Nat.strong_induction_on generalizing r with
      | h n ihn =>
        cases n with
        | zero =>
          simp only [List.map_cons, List.prod_cons, qHermiteAlg, one_mul]
          rw [ih r]
          have hzero : ∀ (l : List ℕ), pureABlockWickSum q (0 :: l) = pureABlockWickSum q l := by
            intro l
            unfold pureABlockWickSum
            have hsum_eq : (0 :: l).sum = l.sum := by simp
            have hslot_eq : ∀ j₁ j₂ : ℕ,
                slotIdxOfList (0 :: l) j₁ = slotIdxOfList (0 :: l) j₂ ↔
                slotIdxOfList l j₁ = slotIdxOfList l j₂ := fun j₁ j₂ => by
              simp [slotIdxOfList]
            refine castPairing_sum hsum_eq _ _ fun p => ?_
            have hiff : noIntraBlockList (0 :: l) p ↔ noIntraBlockList l (castPairing hsum_eq p) := by
              unfold noIntraBlockList
              constructor
              · intro h e he
                have he' := (castPairing_val_mem hsum_eq p e).mp he
                exact mt (hslot_eq e.1.val e.2.val).mpr (by simpa using h _ he')
              · intro h e he
                have he' : (e.1.cast hsum_eq, e.2.cast hsum_eq) ∈ (castPairing hsum_eq p).val := by
                  rw [castPairing_val_mem]; simpa using he
                exact mt (hslot_eq e.1.val e.2.val).mp (by simpa using h _ he')
            rw [hiff]
            split_ifs
            · exact castPairing_crW q hsum_eq p
            · rfl
          exact (hzero (rest ++ List.replicate r 1)).symm
        | succ m =>
          cases m with
          | zero =>
            simp only [List.map_cons, List.prod_cons, qHermiteAlg]
            have hpow : (genA (c := 2) * (rest.map fun n => qHermiteAlg q n).prod) * genA ^ r =
                (rest.map fun n => qHermiteAlg q n).prod * genA ^ (r + 1) := by
              rw [genA_mul_qHermiteAlg_prod_comm, mul_assoc, ← pow_succ']
            rw [hpow, ih (r + 1)]
            have hrep : rest ++ List.replicate (r + 1) 1 = (rest ++ List.replicate r 1) ++ [1] := by
              rw [List.replicate_succ', List.append_assoc]
            rw [hrep, ← pureABlockWickSum_cyclic_one]; rfl
          | succ m' =>
            simp only [List.map_cons, List.prod_cons]
            have hrec : qHermiteAlg (c := 2) q (m' + 2) =
                qHermiteAlg q (m' + 1) * genA - qInt q (m' + 1) • qHermiteAlg q m' := rfl
            rw [hrec, sub_mul, sub_mul, map_sub, smul_mul_assoc, smul_mul_assoc, map_smul]
            have hterm1 : (qHermiteAlg (c := 2) q (m' + 1) * genA *
                (rest.map fun n => qHermiteAlg q n).prod) * genA ^ r =
                (qHermiteAlg q (m' + 1) * (rest.map fun n => qHermiteAlg q n).prod) * genA ^ (r + 1) := by
              rw [mul_assoc (qHermiteAlg q (m' + 1)) genA, genA_mul_qHermiteAlg_prod_comm,
                ← mul_assoc (qHermiteAlg q (m' + 1)), mul_assoc _ genA, ← pow_succ']
            rw [hterm1]
            have ih1 := ihn (m' + 1) (by omega) (r + 1)
            have ih2 := ihn m' (by omega) r
            simp only [List.map_cons, List.prod_cons] at ih1 ih2
            rw [ih1, ih2, smul_eq_mul]
            have hcyc : pureABlockWickSum q ((m' + 1) :: rest ++ List.replicate (r + 1) 1) =
                pureABlockWickSum q (1 :: (m' + 1) :: (rest ++ List.replicate r 1)) := by
              rw [pureABlockWickSum_cyclic_one]
              have hrep : (m' + 1) :: rest ++ List.replicate (r + 1) 1 =
                  ((m' + 1) :: (rest ++ List.replicate r 1)) ++ [1] := by
                rw [List.replicate_succ', List.cons_append, List.cons_append, List.append_assoc]
              rw [hrep]
            rw [hcyc, pureABlockWickSum_one_cons]
            simp only [Nat.add_sub_cancel, List.cons_append]
            ring
  simpa using hgen bs 0

/-- Sum of `ns i` for `i < s` (pure-`A` prefix offset before slot `s`). -/
def aSlotOffset {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < s), ns i

theorem blockSlotOffset_eq_aSlotOffset_add {k : ℕ} (ns : Fin k → ℕ) (s : Fin k) :
    blockSlotOffset ns s = aSlotOffset ns s + s.val := by
  unfold blockSlotOffset aSlotOffset
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  have hcard : (Finset.univ.filter (· < s)).card = (Finset.range s.val).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro n hn
      have hlt : n < s.val := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_trans hlt s.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hcard, Finset.card_range]

theorem list_ofFn_sum_eq {k : ℕ} (ns : Fin k → ℕ) :
    (List.ofFn ns).sum = ∑ i : Fin k, ns i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem slotIdxOfList_ofFn_spec : ∀ {k : ℕ} (ns : Fin k → ℕ) (t : ℕ),
    t < ∑ i : Fin k, ns i →
    ∃ hlt : slotIdxOfList (List.ofFn ns) t < k,
      let s : Fin k := ⟨slotIdxOfList (List.ofFn ns) t, hlt⟩
      aSlotOffset ns s ≤ t ∧ t < aSlotOffset ns s + ns s := by
  intro k
  induction k with
  | zero => intro ns t ht; simp at ht
  | succ m ih =>
    intro ns t ht
    rw [List.ofFn_succ]
    by_cases ht0 : t < ns 0
    · have h0 : slotIdxOfList (ns 0 :: List.ofFn fun i : Fin m => ns i.succ) t = 0 := by
        simp [slotIdxOfList, ht0]
      refine ⟨by rw [h0]; exact Nat.succ_pos m, ?_, ?_⟩
      · simp only [h0, aSlotOffset]
        have hemp : (Finset.univ.filter (· < (0 : Fin (m + 1)))) = ∅ := by
          ext i; simp [Fin.lt_def]
        rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl, hemp, Finset.sum_empty]
        exact Nat.zero_le t
      · simp only [h0, aSlotOffset]
        have hemp : (Finset.univ.filter (· < (0 : Fin (m + 1)))) = ∅ := by
          ext i; simp [Fin.lt_def]
        rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl, hemp, Finset.sum_empty, zero_add]
        exact ht0
    · have ht' : t - ns 0 < ∑ i : Fin m, ns i.succ := by
        rw [Fin.sum_univ_succ] at ht; omega
      obtain ⟨hlt', hlo', hhi'⟩ := ih (fun i => ns i.succ) (t - ns 0) ht'
      have hidx : slotIdxOfList (ns 0 :: List.ofFn fun i : Fin m => ns i.succ) t =
          slotIdxOfList (List.ofFn fun i : Fin m => ns i.succ) (t - ns 0) + 1 := by
        simp only [slotIdxOfList, ht0, ↓reduceIte]; omega
      refine ⟨by rw [hidx]; omega, ?_⟩
      let s' : Fin m := ⟨slotIdxOfList (List.ofFn fun i : Fin m => ns i.succ) (t - ns 0), hlt'⟩
      have hlo'' : aSlotOffset (fun i => ns i.succ) s' ≤ t - ns 0 := hlo'
      have hhi'' : t - ns 0 < aSlotOffset (fun i => ns i.succ) s' + ns s'.succ := hhi'
      have hs_eq : (⟨slotIdxOfList (ns 0 :: List.ofFn fun i : Fin m => ns i.succ) t,
          by rw [hidx]; omega⟩ : Fin (m + 1)) = s'.succ := Fin.ext hidx
      have hoff : aSlotOffset ns s'.succ = ns 0 + aSlotOffset (fun i => ns i.succ) s' := by
        unfold aSlotOffset
        have hflt : Finset.univ.filter (· < s'.succ) =
            insert (0 : Fin (m + 1)) ((Finset.univ.filter (· < s')).image Fin.succ) := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [Fin.succ_pos]
          · intro j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Fin.succ_ne_zero, false_or]
            constructor
            · intro h; exact ⟨j, Fin.succ_lt_succ_iff.mp h, rfl⟩
            · rintro ⟨i, hi, heq⟩; rw [← Fin.succ_inj.mp heq]; exact Fin.succ_lt_succ_iff.mpr hi
        rw [hflt, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
      dsimp only
      rw [hs_eq, hoff]
      exact ⟨by omega, by omega⟩

theorem slotIdxOfList_mono : ∀ (l : List ℕ) {a b : ℕ}, a ≤ b →
    slotIdxOfList l a ≤ slotIdxOfList l b := by
  intro l
  induction l with
  | nil => intro a b _; simp [slotIdxOfList]
  | cons n rest ih =>
    intro a b hab
    by_cases ha : a < n
    · simp [slotIdxOfList, ha]
    · have hb : ¬ b < n := by omega
      simp only [slotIdxOfList, ha, hb, ↓reduceIte]
      exact Nat.add_le_add_left (ih (by omega)) 1

/-- Order-preserving embedding of the `N = ∑ i, ns i` `A`-positions into `Fin (blockWordLen ns)`. -/
def aEmb {k : ℕ} (ns : Fin k → ℕ) : Fin (∑ i : Fin k, ns i) ↪o Fin (blockWordLen ns) :=
  OrderEmbedding.ofStrictMono
    (fun t =>
      let hspec := slotIdxOfList_ofFn_spec ns t.val t.isLt
      let s : Fin k := ⟨slotIdxOfList (List.ofFn ns) t.val, hspec.1⟩
      ⟨t.val + s.val, by
        have hle := blockSlotOffset_add_le ns s
        have hoff := blockSlotOffset_eq_aSlotOffset_add ns s
        have hhi : t.val < aSlotOffset ns s + ns s := hspec.2.2
        omega⟩)
    (fun t₁ t₂ ht => by
      dsimp only
      have hm := slotIdxOfList_mono (List.ofFn ns) (le_of_lt ht)
      exact Fin.mk_lt_mk.mpr (by omega))

theorem blockColor_aEmb {k : ℕ} (ns : Fin k → ℕ) (t : Fin (∑ i : Fin k, ns i)) :
    blockColor ns (aEmb ns t) = 0 := by
  unfold blockColor
  rw [if_neg]
  rintro ⟨r, hr⟩
  have hspec := slotIdxOfList_ofFn_spec ns t.val t.isLt
  let s : Fin k := ⟨slotIdxOfList (List.ofFn ns) t.val, hspec.1⟩
  have hlo : aSlotOffset ns s ≤ t.val := hspec.2.1
  have hhi : t.val < aSlotOffset ns s + ns s := hspec.2.2
  have hoff := blockSlotOffset_eq_aSlotOffset_add ns s
  have hval : (bSlotPos ns r).val = t.val + s.val := congrArg Fin.val hr
  dsimp only [bSlotPos] at hval
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have := blockSlotOffset_add_le_next ns hlt; omega
  · omega
  · have := blockSlotOffset_add_le_next ns hgt; omega

theorem blockSlotOf_aEmb {k : ℕ} (ns : Fin k → ℕ) (t : Fin (∑ i : Fin k, ns i)) :
    (blockSlotOf ns (aEmb ns t)).val = slotIdxOfList (List.ofFn ns) t.val := by
  have hspec := slotIdxOfList_ofFn_spec ns t.val t.isLt
  let s : Fin k := ⟨slotIdxOfList (List.ofFn ns) t.val, hspec.1⟩
  have hlo_t : aSlotOffset ns s ≤ t.val := hspec.2.1
  have hhi_t : t.val < aSlotOffset ns s + ns s := hspec.2.2
  have hoff := blockSlotOffset_eq_aSlotOffset_add ns s
  have hlo : blockSlotOffset ns s ≤ (aEmb ns t).val := by
    change blockSlotOffset ns s ≤ t.val + s.val; omega
  have hhi : (aEmb ns t).val < blockSlotOffset ns s + ns s := by
    change t.val + s.val < blockSlotOffset ns s + ns s; omega
  have heq : blockSlotOf ns (aEmb ns t) = s := by
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have h1 := blockSlotOffset_le_of_blockSlotOf ns (aEmb ns t)
      have h2 := blockSlotOffset_add_le_next ns hgt
      omega
    · unfold blockSlotOf
      exact Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩)
  exact congrArg Fin.val heq

theorem exists_aEmb_of_blockColor_zero {k : ℕ} (ns : Fin k → ℕ)
    {j : Fin (blockWordLen ns)} (hj : blockColor ns j = 0) :
    ∃ t : Fin (∑ i : Fin k, ns i), aEmb ns t = j := by
  let Apos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun x => blockColor ns x = 0
  have hAcard : Apos.card = ∑ i : Fin k, ns i := by
    let Bpos : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun x => blockColor ns x = 1
    have hBcard : Bpos.card = k := by
      have heq : Bpos = Finset.univ.image (bSlotPos ns) := by ext x; simp [Bpos, blockColor]
      rw [heq, Finset.card_image_of_injective _ (bSlotPos_strictMono ns).injective, Finset.card_fin]
    have hdisj : Disjoint Apos Bpos :=
      Finset.disjoint_filter.mpr fun x _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : Apos ∪ Bpos = Finset.univ := by
      ext x; simp only [Apos, Bpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases (blockColor ns x) with ⟨_ | _ | _, hlt⟩
      · simp
      · simp
      · omega
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hBcard] at htot
    have hsum_add : blockWordLen ns = (∑ i : Fin k, ns i) + k := by
      unfold blockWordLen
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  have himg_sub : Finset.univ.image (aEmb ns) ⊆ Apos := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockColor_aEmb ns t⟩
  have himg_eq : Finset.univ.image (aEmb ns) = Apos := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injective _ (aEmb ns).injective, Finset.card_fin, hAcard]
  have hj_mem : j ∈ Finset.univ.image (aEmb ns) := by
    rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hj_mem
  exact ⟨t, ht⟩

/-- **Connected-`B` block-Wick upper bound:** for `q ∈ [0, 1]`,
`0 ≤ connectedBCoeff q ns ≤ (k - 1)!! · q^{∑ ns} · pureABlockWickSum q (List.ofFn ns)`. -/
theorem connectedBCoeff_le_pureABlockWickSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (ns : Fin k → ℕ) :
    0 ≤ connectedBCoeff q ns ∧
      connectedBCoeff q ns ≤
        (doubleFact (k - 1) : ℝ) * q ^ (∑ i : Fin k, ns i) *
          pureABlockWickSum q (List.ofFn ns) := by
  classical
  let N := ∑ i : Fin k, ns i
  have hN_eq : (List.ofFn ns).sum = N := list_ofFn_sum_eq ns
  have hnn : 0 ≤ connectedBCoeff q ns := by
    unfold connectedBCoeff
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    split_ifs with h
    · exact (blockPairingWeight_le_damp_AA hq0 hq1 ns p h.1 h.2.1 h.2.2).1
    · exact le_rfl
  refine ⟨hnn, ?_⟩
  let bEmb : Fin k ↪o Fin (blockWordLen ns) :=
    OrderEmbedding.ofStrictMono (bSlotPos ns) (bSlotPos_strictMono ns)
  -- For any color-matching pairing `p`, split `p` into `(pA, pB) : SynchronizedPairing N × SynchronizedPairing k`!
  let splitA (p : SynchronizedPairing (blockWordLen ns))
      (hmatch : synchronizedPairMatches p (blockColor ns)) : SynchronizedPairing N :=
    (pairPartnerEquiv N).symm
      ⟨fun t =>
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        Classical.choose (exists_aEmb_of_blockColor_zero ns h0),
       by
        intro t
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        set t₁ := Classical.choose (exists_aEmb_of_blockColor_zero ns h0)
        have ht₁ : aEmb ns t₁ = pairPartner p (aEmb ns t) :=
          Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
        have h0' : blockColor ns (pairPartner p (aEmb ns t₁)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        apply (aEmb ns).injective
        rw [Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0'), ht₁, pairPartner_involutive],
       by
        intro t heq
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        have heq' : Classical.choose (exists_aEmb_of_blockColor_zero ns h0) = t := heq
        have ht₁ : aEmb ns (Classical.choose (exists_aEmb_of_blockColor_zero ns h0)) =
            pairPartner p (aEmb ns t) :=
          Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
        rw [heq'] at ht₁
        exact pairPartner_ne p (aEmb ns t) ht₁.symm⟩
  let splitBInv (p : SynchronizedPairing (blockWordLen ns))
      (hmatch : synchronizedPairMatches p (blockColor ns)) : FpfInvolution k :=
      ⟨fun s =>
        have h1 : blockColor ns (pairPartner p (bSlotPos ns s)) = 1 := by
          rw [pairPartner_matches p (blockColor ns) hmatch]
          simp [blockColor]
        have hex : ∃ r : Fin k, bSlotPos ns r = pairPartner p (bSlotPos ns s) := by
          unfold blockColor at h1
          by_contra hno
          rw [if_neg hno] at h1
          exact absurd h1 (by decide)
        Classical.choose hex,
       by
        intro s
        have hex (r : Fin k) : ∃ r' : Fin k, bSlotPos ns r' = pairPartner p (bSlotPos ns r) := by
          have h1 : blockColor ns (pairPartner p (bSlotPos ns r)) = 1 := by
            rw [pairPartner_matches p (blockColor ns) hmatch]; simp [blockColor]
          unfold blockColor at h1; by_contra hno; rw [if_neg hno] at h1; exact absurd h1 (by decide)
        set s₁ := Classical.choose (hex s)
        have hs₁ : bSlotPos ns s₁ = pairPartner p (bSlotPos ns s) := Classical.choose_spec (hex s)
        apply (bSlotPos_strictMono ns).injective
        rw [Classical.choose_spec (hex s₁), hs₁, pairPartner_involutive],
       by
        intro s heq
        have hex : ∃ r' : Fin k, bSlotPos ns r' = pairPartner p (bSlotPos ns s) := by
          have h1 : blockColor ns (pairPartner p (bSlotPos ns s)) = 1 := by
            rw [pairPartner_matches p (blockColor ns) hmatch]; simp [blockColor]
          unfold blockColor at h1; by_contra hno; rw [if_neg hno] at h1; exact absurd h1 (by decide)
        have heq' : Classical.choose hex = s := heq
        have hs₁ := Classical.choose_spec hex
        rw [heq'] at hs₁
        exact pairPartner_ne p (bSlotPos ns s) hs₁.symm⟩
  let splitB (p : SynchronizedPairing (blockWordLen ns))
      (hmatch : synchronizedPairMatches p (blockColor ns)) : SynchronizedPairing k :=
    (pairPartnerEquiv k).symm (splitBInv p hmatch)
  have hsplitA_partner : ∀ p hmatch (t : Fin N),
      aEmb ns (pairPartner (splitA p hmatch) t) = pairPartner p (aEmb ns t) := by
    intro p hmatch t
    have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv N).apply_symm_apply
      ⟨fun t =>
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        Classical.choose (exists_aEmb_of_blockColor_zero ns h0),
       by
        intro t
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        set t₁ := Classical.choose (exists_aEmb_of_blockColor_zero ns h0)
        have ht₁ : aEmb ns t₁ = pairPartner p (aEmb ns t) :=
          Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
        have h0' : blockColor ns (pairPartner p (aEmb ns t₁)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        apply (aEmb ns).injective
        rw [Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0'), ht₁, pairPartner_involutive],
       by
        intro t heq
        have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
          rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]
        have heq' : Classical.choose (exists_aEmb_of_blockColor_zero ns h0) = t := heq
        have ht₁ : aEmb ns (Classical.choose (exists_aEmb_of_blockColor_zero ns h0)) =
            pairPartner p (aEmb ns t) :=
          Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
        rw [heq'] at ht₁
        exact pairPartner_ne p (aEmb ns t) ht₁.symm⟩)) t
    change pairPartner (splitA p hmatch) t = _ at h
    rw [h]
    exact Classical.choose_spec (exists_aEmb_of_blockColor_zero ns
      (by rw [pairPartner_matches p (blockColor ns) hmatch, blockColor_aEmb]))
  have hsplitB_partner : ∀ p hmatch (s : Fin k),
      bEmb (pairPartner (splitB p hmatch) s) = pairPartner p (bEmb s) := by
    intro p hmatch s
    have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv k).apply_symm_apply (splitBInv p hmatch))) s
    change pairPartner (splitB p hmatch) s = (splitBInv p hmatch).val s at h
    rw [h]
    exact Classical.choose_spec (by
      have h1 : blockColor ns (pairPartner p (bSlotPos ns s)) = 1 := by
        rw [pairPartner_matches p (blockColor ns) hmatch]; simp [blockColor]
      unfold blockColor at h1; by_contra hno; rw [if_neg hno] at h1; exact absurd h1 (by decide) :
      ∃ r : Fin k, bSlotPos ns r = pairPartner p (bSlotPos ns s))
  -- Injectivity of `p ↦ (splitA p, splitB p)` on matching pairings
  have hsplit_inj : ∀ p₁ h₁ p₂ h₂,
      splitA p₁ h₁ = splitA p₂ h₂ → splitB p₁ h₁ = splitB p₂ h₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ hA hB
    apply (pairPartnerEquiv (blockWordLen ns)).injective
    apply Subtype.ext; funext j
    change pairPartner p₁ j = pairPartner p₂ j
    by_cases hj : blockColor ns j = 0
    · obtain ⟨t, rfl⟩ := exists_aEmb_of_blockColor_zero ns hj
      rw [← hsplitA_partner p₁ h₁ t, ← hsplitA_partner p₂ h₂ t, hA]
    · have hj1 : ∃ s : Fin k, bSlotPos ns s = j := by
        unfold blockColor at hj; by_contra hno; rw [if_neg hno] at hj; exact hj rfl
      obtain ⟨s, rfl⟩ := hj1
      have h1' := hsplitB_partner p₁ h₁ s
      have h2' := hsplitB_partner p₂ h₂ s
      change bSlotPos ns (pairPartner (splitB p₁ h₁) s) = pairPartner p₁ (bSlotPos ns s) at h1'
      change bSlotPos ns (pairPartner (splitB p₂ h₂) s) = pairPartner p₂ (bSlotPos ns s) at h2'
      rw [← h1', ← h2', hB]
  -- `noIntraSlotA ns p → noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm (splitA p hmatch))`
  have hsplitA_noIntra : ∀ p hmatch, noIntraSlotA ns p →
      noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm (splitA p hmatch)) := by
    intro p hmatch hno e he
    have he' := (castPairing_val_mem hN_eq.symm (splitA p hmatch) e).mp he
    obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner (splitA p hmatch) _ _).mp he'
    have he_p : (aEmb ns (e.1.cast hN_eq), aEmb ns (e.2.cast hN_eq)) ∈ p.val := by
      rw [mem_pairing_iff_pairPartner]
      exact ⟨(aEmb ns).strictMono hlt, by rw [← hsplitA_partner p hmatch, hpar]⟩
    have hne := hno _ he_p (blockColor_aEmb ns _)
    intro heq
    apply hne
    apply Fin.ext
    rw [blockSlotOf_aEmb, blockSlotOf_aEmb]
    simpa using heq
  -- `blockAAWeight q ns p = pureACrossingWeight q (splitA p hmatch)`
  have hsplitA_AA : ∀ p hmatch,
      blockAAWeight q ns p =
        ∏ e ∈ (splitA p hmatch).val.toFinset, ∏ f ∈ (splitA p hmatch).val.toFinset,
          if replicaOrientedCrossing e f then q else 1 := by
    intro p hmatch
    let SA := p.val.toFinset.filter fun e => blockColor ns e.1 = 0
    have hSA_eq : SA = (splitA p hmatch).val.toFinset.image (fun e => (aEmb ns e.1, aEmb ns e.2)) := by
      ext ⟨u, v⟩
      simp only [SA, Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Prod.exists]
      constructor
      · rintro ⟨huv, hu0⟩
        obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner p u v).mp huv
        have hv0 : blockColor ns v = 0 := by rw [← hpar, pairPartner_matches p _ hmatch, hu0]
        obtain ⟨t₁, rfl⟩ := exists_aEmb_of_blockColor_zero ns hu0
        obtain ⟨t₂, rfl⟩ := exists_aEmb_of_blockColor_zero ns hv0
        refine ⟨t₁, t₂, (mem_pairing_iff_pairPartner (splitA p hmatch) t₁ t₂).mpr ⟨?_, ?_⟩, rfl⟩
        · exact (aEmb ns).strictMono.lt_iff_lt.mp hlt
        · exact (aEmb ns).injective (by rw [hsplitA_partner p hmatch, hpar])
      · rintro ⟨t₁, t₂, ht, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner (splitA p hmatch) t₁ t₂).mp ht
        refine ⟨(mem_pairing_iff_pairPartner p _ _).mpr ⟨(aEmb ns).strictMono hlt, ?_⟩, blockColor_aEmb ns t₁⟩
        rw [← hsplitA_partner p hmatch, hpar]
    have hf_inj : Function.Injective (fun e : Fin N × Fin N => (aEmb ns e.1, aEmb ns e.2)) := by
      intro e₁ e₂ h; exact Prod.ext ((aEmb ns).injective (congrArg Prod.fst h)) ((aEmb ns).injective (congrArg Prod.snd h))
    unfold blockAAWeight
    have houter : (∏ e ∈ p.val.toFinset, ∏ f ∈ p.val.toFinset,
        if replicaOrientedCrossing e f ∧ blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0 then q else 1) =
        ∏ e ∈ SA, ∏ f ∈ SA, if replicaOrientedCrossing e f then q else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not p.val.toFinset (fun e => blockColor ns e.1 = 0)]
      have h1 : (∏ e ∈ p.val.toFinset.filter (fun e => ¬ blockColor ns e.1 = 0),
          ∏ f ∈ p.val.toFinset,
            if replicaOrientedCrossing e f ∧ blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0 then q else 1) = 1 := by
        refine Finset.prod_eq_one fun e he => Finset.prod_eq_one fun f _ => ?_
        rw [if_neg]; intro h; exact (Finset.mem_filter.mp he).2 h.2.1
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun e he => ?_
      have he0 : blockColor ns e.1 = 0 := (Finset.mem_filter.mp he).2
      rw [← Finset.prod_filter_mul_prod_filter_not p.val.toFinset (fun f => blockColor ns f.1 = 0)]
      have h2 : (∏ f ∈ p.val.toFinset.filter (fun f => ¬ blockColor ns f.1 = 0),
          if replicaOrientedCrossing e f ∧ blockColor ns e.1 = 0 ∧ blockColor ns f.1 = 0 then q else 1) = 1 := by
        refine Finset.prod_eq_one fun f hf => ?_
        rw [if_neg]; intro h; exact (Finset.mem_filter.mp hf).2 h.2.2
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun f hf => ?_
      have hf0 : blockColor ns f.1 = 0 := (Finset.mem_filter.mp hf).2
      simp [he0, hf0]
    rw [houter, hSA_eq, Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Finset.prod_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.prod_congr rfl fun f _ => ?_
    have hcr_iff : replicaOrientedCrossing (aEmb ns e.1, aEmb ns e.2) (aEmb ns f.1, aEmb ns f.2) ↔
        replicaOrientedCrossing e f := by
      simp only [replicaOrientedCrossing, OrderEmbedding.lt_iff_lt]
    rw [if_congr hcr_iff rfl rfl]
  -- Now bound `connectedBCoeff q ns` by summing over `(pA, pB)` via injectivity!
  have hnodup_all : (replicaPairings (List.finRange (blockWordLen ns))).attach.Nodup :=
    List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange _))
  have hnodup_N : (replicaPairings (List.finRange N)).attach.Nodup :=
    List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange _))
  have hnodup_k : (replicaPairings (List.finRange k)).attach.Nodup :=
    List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange _))
  let Pgood : Finset (SynchronizedPairing (blockWordLen ns)) :=
    (replicaPairings (List.finRange (blockWordLen ns))).attach.toFinset.filter fun p =>
      synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p
  have hconn_eq : connectedBCoeff q ns = ∑ p ∈ Pgood, blockPairingWeight q ns p := by
    unfold connectedBCoeff
    rw [← List.sum_toFinset _ hnodup_all, Finset.sum_filter]
  let FN : Finset (SynchronizedPairing N) := (replicaPairings (List.finRange N)).attach.toFinset
  let Fk : Finset (SynchronizedPairing k) := (replicaPairings (List.finRange k)).attach.toFinset
  let wA (pA : SynchronizedPairing N) : ℝ :=
    if noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) then
      ∏ e ∈ pA.val.toFinset, ∏ f ∈ pA.val.toFinset, if replicaOrientedCrossing e f then q else 1
    else 0
  have hsum_A : ∑ pA ∈ FN, wA pA = pureABlockWickSum q (List.ofFn ns) := by
    rw [List.sum_toFinset _ hnodup_N]
    unfold pureABlockWickSum
    symm
    refine castPairing_sum hN_eq _ _ fun p => ?_
    have hcast_back : castPairing hN_eq.symm (castPairing hN_eq p) = p := by
      have aux : ∀ {m₁ m₂ : ℕ} (heq : m₁ = m₂) (q' : SynchronizedPairing m₁),
          castPairing heq.symm (castPairing heq q') = q' := fun heq q' => by subst heq; rfl
      exact aux hN_eq p
    dsimp only [wA]
    rw [hcast_back]
    split_ifs
    · exact castPairing_crW q hN_eq p
    · rfl
  have hFk_card : (Fk.card : ℝ) ≤ (doubleFact (k - 1) : ℝ) := by
    have hc : Fk.card = (replicaPairings (List.finRange k)).length := by
      rw [List.toFinset_card_of_nodup hnodup_k, List.length_attach]
    rw [hc]
    exact_mod_cast (by simpa [List.length_finRange] using
      replicaPairings_length_le_doubleFact (List.finRange k))
  have hpair_prod : ∑ x ∈ FN ×ˢ Fk, q ^ N * wA x.1 =
      (Fk.card : ℝ) * q ^ N * pureABlockWickSum q (List.ofFn ns) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_A]
    ring
  have hpure_nn : 0 ≤ pureABlockWickSum q (List.ofFn ns) := by
    rw [← hsum_A]
    refine Finset.sum_nonneg fun pA _ => ?_
    dsimp only [wA]; split_ifs
    · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
    · exact le_rfl
  rw [hconn_eq]
  let phi : {p // p ∈ Pgood} → SynchronizedPairing N × SynchronizedPairing k :=
    fun ⟨p, hp⟩ => (splitA p (Finset.mem_filter.mp hp).2.1, splitB p (Finset.mem_filter.mp hp).2.1)
  have hphi_inj : Function.Injective phi := by
    intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    apply Subtype.ext
    exact hsplit_inj p₁ (Finset.mem_filter.mp hp₁).2.1 p₂ (Finset.mem_filter.mp hp₂).2.1
      (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have hphi_sub : Pgood.attach.image phi ⊆ FN ×ˢ Fk := by
    intro x hx
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_attach _ _),
      List.mem_toFinset.mpr (List.mem_attach _ _)⟩
  have hle_prod : ∑ p ∈ Pgood, blockPairingWeight q ns p ≤ ∑ x ∈ FN ×ˢ Fk, q ^ N * wA x.1 := by
    calc ∑ p ∈ Pgood, blockPairingWeight q ns p
        = ∑ p ∈ Pgood.attach, blockPairingWeight q ns p.val := (Finset.sum_attach Pgood _).symm
      _ ≤ ∑ p ∈ Pgood.attach, q ^ N * wA (phi p).1 := by
          refine Finset.sum_le_sum fun ⟨p, hp⟩ _ => ?_
          obtain ⟨hmatch, hno, hconn⟩ := (Finset.mem_filter.mp hp).2
          have h1 := (blockPairingWeight_le_damp_AA hq0 hq1 ns p hmatch hno hconn).2
          have h2 : wA (phi ⟨p, hp⟩).1 = blockAAWeight q ns p := by
            dsimp only [phi, wA]
            rw [if_pos (hsplitA_noIntra p hmatch hno), hsplitA_AA p hmatch]
          rwa [h2]
      _ = ∑ x ∈ Pgood.attach.image phi, q ^ N * wA x.1 :=
          (Finset.sum_image (f := fun x : SynchronizedPairing N × SynchronizedPairing k => q ^ N * wA x.1)
            (fun _ _ _ _ h => hphi_inj h)).symm
      _ ≤ ∑ x ∈ FN ×ˢ Fk, q ^ N * wA x.1 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hphi_sub fun x _ _ => ?_
          refine mul_nonneg (pow_nonneg hq0 _) ?_
          dsimp only [wA]; split_ifs
          · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
          · exact le_rfl
  calc ∑ p ∈ Pgood, blockPairingWeight q ns p
      ≤ ∑ x ∈ FN ×ˢ Fk, q ^ N * wA x.1 := hle_prod
    _ = (Fk.card : ℝ) * q ^ N * pureABlockWickSum q (List.ofFn ns) := hpair_prod
    _ ≤ (doubleFact (k - 1) : ℝ) * q ^ N * pureABlockWickSum q (List.ofFn ns) := by
        have hqN : 0 ≤ q ^ N := pow_nonneg hq0 _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFk_card hqN) hpure_nn

theorem evalPolyA_list_prod {c : ℕ} [NeZero c] (ps : List (Polynomial ℝ)) :
    evalPolyA (c := c) ps.prod = (ps.map (evalPolyA (c := c))).prod := by
  induction ps with
  | nil => simp [evalPolyA]
  | cons p rest ih =>
    simp only [List.prod_cons, List.map_cons]
    unfold evalPolyA at ih ⊢
    rw [map_mul, ih]

theorem evalPolyA_fin_prod {c : ℕ} [NeZero c] {k : ℕ} (ps : Fin k → Polynomial ℝ) :
    evalPolyA (c := c) (∏ i : Fin k, ps i) = (List.ofFn fun i : Fin k => evalPolyA (c := c) (ps i)).prod := by
  have h1 : (∏ i : Fin k, ps i) = (List.ofFn ps).prod := by
    induction k with
    | zero => simp
    | succ m ih => rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ih]
  rw [h1, evalPolyA_list_prod, List.map_ofFn]; rfl

/-- **Exact exponential decay of normalized connected `B`-cumulant coefficients:**
`0 ≤ connectedBNormCoeff hl ns` and
`|connectedBNormCoeff hl ns| ≤ (k - 1)!! · (qHermiteConst lam)^k · q^{∑ ns} · ∏ (ns i + 1)`. -/
theorem connectedBNormCoeff_nonneg {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ns : Fin k → ℕ) :
    0 ≤ connectedBNormCoeff hl ns := by
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)).le
  unfold connectedBNormCoeff
  exact div_nonneg (connectedBCoeff_le_pureABlockWickSum hq0 hq1 ns).1
    (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)

theorem connectedBNormCoeff_abs_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} (ns : Fin k → ℕ) :
    |connectedBNormCoeff hl ns| ≤
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k *
        (canonicalHeatQ lam) ^ (∑ i : Fin k, ns i) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hden_pos : 0 < ∏ i : Fin k, Real.sqrt (qFact q (ns i)) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (qFact_pos hq0.le (ns i))
  rw [abs_of_nonneg (connectedBNormCoeff_nonneg hl ns)]
  unfold connectedBNormCoeff
  have hbd := (connectedBCoeff_le_pureABlockWickSum hq0.le hq1.le ns).2
  have hwick : pureABlockWickSum q (List.ofFn ns) =
      synchronizedTrace (nativeQ q) (evalPolyA (c := 2) (∏ i : Fin k, qHermitePoly q (ns i))) := by
    rw [← synchronizedTrace_pureAProduct_eq_blockWick q (List.ofFn ns), evalPolyA_fin_prod]
    congr 1
    rw [List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i => (evalPolyA_qHermitePoly (c := 2) q (ns i)).symm))
  have hint : synchronizedTrace (nativeQ q) (evalPolyA (c := 2) (∏ i : Fin k, qHermitePoly q (ns i))) =
      ∫ x, (∏ i : Fin k, (qHermitePoly q (ns i)).eval x) ∂(qLaw hl : Measure ℝ) := by
    rw [synchronizedTrace_evalPolyA_eq_integral hl (nativeQ q) rfl]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Polynomial.eval_prod]
  have hdiv_int : pureABlockWickSum q (List.ofFn ns) / ∏ i : Fin k, Real.sqrt (qFact q (ns i)) =
      ∫ x, (∏ i : Fin k, orthoQHermite lam (ns i) x) ∂(qLaw hl : Measure ℝ) := by
    rw [hwick, hint, div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [qLaw_ae_mem_Icc hl] with x hx
    have hprod_eval : (∏ i : Fin k, (qHermitePoly q (ns i)).eval x) =
        (∏ i : Fin k, Real.sqrt (qFact q (ns i))) * ∏ i : Fin k, orthoQHermite lam (ns i) x := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => qHermitePoly_eval_eq_ortho hl (ns i) hx
    rw [hprod_eval, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
  have hint_le : (∫ x, (∏ i : Fin k, orthoQHermite lam (ns i) x) ∂(qLaw hl : Measure ℝ)) ≤
      (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
    have hcont : Continuous (fun x => ∏ i : Fin k, orthoQHermite lam (ns i) x) :=
      continuous_finset_prod _ fun i _ => orthoQHermite_continuous lam (ns i)
    have hint_f : Integrable (fun x => ∏ i : Fin k, orthoQHermite lam (ns i) x) (qLaw hl : Measure ℝ) :=
      qLaw_integrable_of_continuousOn hl hcont.continuousOn
    have hconst_int : Integrable (fun _ : ℝ => (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1))
        (qLaw hl : Measure ℝ) := integrable_const _
    have hae : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
        (∏ i : Fin k, orthoQHermite lam (ns i) x) ≤
          (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      calc (∏ i : Fin k, orthoQHermite lam (ns i) x)
          ≤ |∏ i : Fin k, orthoQHermite lam (ns i) x| := le_abs_self _
        _ = ∏ i : Fin k, |orthoQHermite lam (ns i) x| := Finset.abs_prod _ _
        _ ≤ ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ns i) hx
        _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hle := integral_mono_ae hint_f hconst_int hae
    have hprob : (qLaw hl : Measure ℝ).real Set.univ = 1 := by
      haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := inferInstance
      simp
    simpa [integral_const, hprob] using hle
  calc connectedBCoeff q ns / ∏ i : Fin k, Real.sqrt (qFact q (ns i))
      ≤ ((doubleFact (k - 1) : ℝ) * q ^ (∑ i : Fin k, ns i) * pureABlockWickSum q (List.ofFn ns)) /
          ∏ i : Fin k, Real.sqrt (qFact q (ns i)) :=
        div_le_div_of_nonneg_right hbd hden_pos.le
    _ = (doubleFact (k - 1) : ℝ) * q ^ (∑ i : Fin k, ns i) *
          (pureABlockWickSum q (List.ofFn ns) / ∏ i : Fin k, Real.sqrt (qFact q (ns i))) := by
        rw [mul_div_assoc]
    _ = (doubleFact (k - 1) : ℝ) * q ^ (∑ i : Fin k, ns i) *
          (∫ x, (∏ i : Fin k, orthoQHermite lam (ns i) x) ∂(qLaw hl : Measure ℝ)) := by
        rw [hdiv_int]
    _ ≤ (doubleFact (k - 1) : ℝ) * q ^ (∑ i : Fin k, ns i) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * q ^ (∑ i : Fin k, ns i) *
          ∏ i : Fin k, ((ns i : ℝ) + 1) := by ring

/-- **Exact `k = 2` Mehler normalization:** `connectedBNormCoeff hl ns = δ_{ns 0, ns 1} · (q^2)^{ns 0}`. -/
theorem connectedBNormCoeff_pair {lam : ℝ} (hl : 0 < lam) (ns : Fin 2 → ℕ) :
    connectedBNormCoeff hl ns = if ns 0 = ns 1 then (canonicalHeatQ lam ^ 2) ^ (ns 0) else 0 := by
  classical
  let q := canonicalHeatQ lam
  let m := ns 0
  let n := ns 1
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hN : ∑ i : Fin 2, ns i = m + n := by rw [Fin.sum_univ_two]
  have hL : blockWordLen ns = m + 1 + n + 1 := by
    unfold blockWordLen; rw [Fin.sum_univ_two]; ring
  have hb0_val : (bSlotPos ns 0).val = m := by
    unfold bSlotPos blockSlotOffset
    have hemp : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by ext x; simp [Fin.lt_def]
    change (∑ i ∈ Finset.univ.filter (· < (0 : Fin 2)), (ns i + 1)) + ns 0 = m
    rw [hemp, Finset.sum_empty, zero_add]
  have hb1_val : (bSlotPos ns 1).val = m + 1 + n := by
    unfold bSlotPos blockSlotOffset
    have hflt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by
      ext x; fin_cases x <;> simp
    change (∑ i ∈ Finset.univ.filter (· < (1 : Fin 2)), (ns i + 1)) + ns 1 = m + 1 + n
    rw [hflt, Finset.sum_singleton]
  -- Every matching pairing on `Fin 2` has `pairPartner p (bSlotPos 0) = bSlotPos 1`!
  have hBpair : ∀ p : SynchronizedPairing (blockWordLen ns),
      synchronizedPairMatches p (blockColor ns) →
      pairPartner p (bSlotPos ns 0) = bSlotPos ns 1 := by
    intro p hmatch
    have hcol : blockColor ns (pairPartner p (bSlotPos ns 0)) = 1 := by
      rw [pairPartner_matches p _ hmatch]; simp [blockColor]
    have hex : ∃ s : Fin 2, bSlotPos ns s = pairPartner p (bSlotPos ns 0) := by
      unfold blockColor at hcol; by_contra hno; rw [if_neg hno] at hcol; exact absurd hcol (by decide)
    obtain ⟨s, hs⟩ := hex
    fin_cases s
    · exact absurd hs.symm (pairPartner_ne p _)
    · exact hs.symm
  -- Every matching intra-slot-free pairing pairs `A`s in slot 0 exclusively with `A`s in slot 1 (hence `m = n`!)
  have hslot_of_val : ∀ j : Fin (blockWordLen ns), blockColor ns j = 0 →
      (blockSlotOf ns j = 0 ↔ j.val < m) ∧ (blockSlotOf ns j = 1 ↔ m < j.val) := by
    intro j hj
    have hne0 : j.val ≠ m := fun h => by
      have : j = bSlotPos ns 0 := Fin.ext (h.trans hb0_val.symm)
      rw [this] at hj; simp [blockColor] at hj
    have hne1 : j.val ≠ m + 1 + n := fun h => by
      have : j = bSlotPos ns 1 := Fin.ext (h.trans hb1_val.symm)
      rw [this] at hj; simp [blockColor] at hj
    have hoff0 : blockSlotOffset ns 0 = 0 := by
      unfold blockSlotOffset; have hemp : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by ext x; simp [Fin.lt_def]
      rw [hemp, Finset.sum_empty]
    have hoff1 : blockSlotOffset ns 1 = m + 1 := by
      unfold blockSlotOffset; have hflt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by
        ext x; fin_cases x <;> simp
      rw [hflt, Finset.sum_singleton]
    have hmax1 : blockSlotOf ns j = 1 ↔ m + 1 ≤ j.val := by
      constructor
      · intro h; have := blockSlotOffset_le_of_blockSlotOf ns j; rw [h, hoff1] at this; exact this
      · intro h
        have hle : (1 : Fin 2) ≤ blockSlotOf ns j := by
          unfold blockSlotOf
          exact Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoff1]; exact h⟩)
        exact le_antisymm (Fin.le_last _) hle
    have hmax0 : blockSlotOf ns j = 0 ↔ j.val < m + 1 := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have h1 := hmax1.mpr hge; rw [h] at h1; exact absurd h1 (by decide)
      · intro h
        by_contra hne
        have h1 : blockSlotOf ns j = 1 := by
          rcases h' : blockSlotOf ns j with ⟨_ | _ | _, hlt⟩
          · exact absurd (Fin.ext (congrArg Fin.val h')) hne
          · rfl
          · omega
        have := hmax1.mp h1; omega
    constructor
    · rw [hmax0]; omega
    · rw [hmax1]; omega
  -- Case split on `m = n`!
  by_cases hmn : m = n
  · rw [if_pos hmn]
    -- Show `connectedBCoeff q ns = (q^2)^m * pureABlockWickSum q [m, n]`!
    have hconn_eq : connectedBCoeff q ns = (q ^ 2) ^ m * pureABlockWickSum q (List.ofFn ns) := by
      have hnodup_all : (replicaPairings (List.finRange (blockWordLen ns))).attach.Nodup :=
        List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange _))
      have hN_eq : (List.ofFn ns).sum = ∑ i : Fin 2, ns i := list_ofFn_sum_eq ns
      have hnodup_N : (replicaPairings (List.finRange (∑ i : Fin 2, ns i))).attach.Nodup :=
        List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange _))
      -- Bijection between `Pgood` and `{pA : SynchronizedPairing (∑ i, ns i) | noIntraBlockList (List.ofFn ns) pA}`!
      let embBInv (pA : SynchronizedPairing (∑ i : Fin 2, ns i)) : FpfInvolution (blockWordLen ns) :=
          ⟨fun j =>
            if hj : blockColor ns j = 0 then
              aEmb ns (pairPartner pA (Classical.choose (exists_aEmb_of_blockColor_zero ns hj)))
            else if j = bSlotPos ns 0 then bSlotPos ns 1 else bSlotPos ns 0,
           by
            intro j
            by_cases hj : blockColor ns j = 0
            · simp only [dif_pos hj, dif_pos (blockColor_aEmb ns _)]
              have hch : Classical.choose (exists_aEmb_of_blockColor_zero ns (blockColor_aEmb ns
                  (pairPartner pA (Classical.choose (exists_aEmb_of_blockColor_zero ns hj))))) =
                  pairPartner pA (Classical.choose (exists_aEmb_of_blockColor_zero ns hj)) :=
                (aEmb ns).injective (Classical.choose_spec (exists_aEmb_of_blockColor_zero ns
                  (blockColor_aEmb ns (pairPartner pA (Classical.choose (exists_aEmb_of_blockColor_zero ns hj))))))
              rw [hch, pairPartner_involutive]
              exact Classical.choose_spec (exists_aEmb_of_blockColor_zero ns hj)
            · have hb : j = bSlotPos ns 0 ∨ j = bSlotPos ns 1 := by
                have h1 : blockColor ns j = 1 := by
                  rcases hcol : blockColor ns j with ⟨_ | _ | _, hlt⟩
                  · exact absurd (Fin.ext (congrArg Fin.val hcol)) hj
                  · rfl
                  · omega
                unfold blockColor at h1
                have hex : ∃ s : Fin 2, bSlotPos ns s = j := by
                  by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
                obtain ⟨s, hs⟩ := hex
                rcases s with ⟨_ | _ | _, hlt⟩
                · left; exact hs.symm
                · right; exact hs.symm
                · omega
              have hne01 : bSlotPos ns 1 ≠ bSlotPos ns 0 := fun h => by
                have := congrArg Fin.val h; omega
              have hb0_col : blockColor ns (bSlotPos ns 0) ≠ 0 := by simp [blockColor]
              have hb1_col : blockColor ns (bSlotPos ns 1) ≠ 0 := by simp [blockColor]
              rcases hb with rfl | rfl
              · simp [hb0_col, hb1_col, hne01]
              · simp [hb0_col, hb1_col, hne01],
           by
            intro j
            by_cases hj : blockColor ns j = 0
            · simp only [dif_pos hj]
              intro heq
              have hspec := Classical.choose_spec (exists_aEmb_of_blockColor_zero ns hj)
              exact pairPartner_ne pA _ ((aEmb ns).injective (heq.trans hspec.symm))
            · have hne01 : bSlotPos ns 1 ≠ bSlotPos ns 0 := fun h => by
                have := congrArg Fin.val h; omega
              have hb : j = bSlotPos ns 0 ∨ j = bSlotPos ns 1 := by
                have h1 : blockColor ns j = 1 := by
                  rcases hcol : blockColor ns j with ⟨_ | _ | _, hlt⟩
                  · exact absurd (Fin.ext (congrArg Fin.val hcol)) hj
                  · rfl
                  · omega
                unfold blockColor at h1
                have hex : ∃ s : Fin 2, bSlotPos ns s = j := by
                  by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
                obtain ⟨s, hs⟩ := hex
                rcases s with ⟨_ | _ | _, hlt⟩
                · left; exact hs.symm
                · right; exact hs.symm
                · omega
              rcases hb with rfl | rfl
              · simp only [dif_neg hj, ↓reduceIte]; exact hne01
              · simp only [dif_neg hj, if_neg hne01]; exact hne01.symm⟩
      let embB (pA : SynchronizedPairing (∑ i : Fin 2, ns i)) : SynchronizedPairing (blockWordLen ns) :=
        (pairPartnerEquiv (blockWordLen ns)).symm (embBInv pA)
      have hembB_partner_A : ∀ pA (t : Fin (∑ i : Fin 2, ns i)),
          pairPartner (embB pA) (aEmb ns t) = aEmb ns (pairPartner pA t) := by
        intro pA t
        have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv (blockWordLen ns)).apply_symm_apply (embBInv pA))) (aEmb ns t)
        change pairPartner (embB pA) (aEmb ns t) = (embBInv pA).val (aEmb ns t) at h
        rw [h]; dsimp only [embBInv]
        rw [dif_pos (blockColor_aEmb ns t)]
        congr 2
        exact (aEmb ns).injective (Classical.choose_spec (exists_aEmb_of_blockColor_zero ns (blockColor_aEmb ns t)))
      have hembB_partner_B0 : ∀ pA, pairPartner (embB pA) (bSlotPos ns 0) = bSlotPos ns 1 := by
        intro pA
        have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv (blockWordLen ns)).apply_symm_apply (embBInv pA))) (bSlotPos ns 0)
        change pairPartner (embB pA) (bSlotPos ns 0) = (embBInv pA).val (bSlotPos ns 0) at h
        rw [h]; dsimp only [embBInv]
        rw [dif_neg (by simp [blockColor]), if_pos rfl]
      have hembB_partner_B1 : ∀ pA, pairPartner (embB pA) (bSlotPos ns 1) = bSlotPos ns 0 := by
        intro pA
        rw [← hembB_partner_B0 pA, pairPartner_involutive]
      have hembB_inj : Function.Injective embB := by
        intro p₁ p₂ heq
        apply (pairPartnerEquiv _).injective; apply Subtype.ext; funext t
        change pairPartner p₁ t = pairPartner p₂ t
        apply (aEmb ns).injective
        rw [← hembB_partner_A p₁ t, ← hembB_partner_A p₂ t, heq]
      have hembB_match : ∀ pA, synchronizedPairMatches (embB pA) (blockColor ns) := by
        intro pA
        rw [synchronized_pair_matches_iff]
        intro idx
        have hpar : pairPartner (embB pA) ((embB pA).val.get idx).1 = ((embB pA).val.get idx).2 :=
          ((mem_pairing_iff_pairPartner _ _ _).mp (List.get_mem _ idx)).2
        rw [← hpar]
        by_cases hj : blockColor ns ((embB pA).val.get idx).1 = 0
        · obtain ⟨t, ht⟩ := exists_aEmb_of_blockColor_zero ns hj
          rw [← ht, hembB_partner_A, blockColor_aEmb, blockColor_aEmb]
        · have hb : ((embB pA).val.get idx).1 = bSlotPos ns 0 ∨ ((embB pA).val.get idx).1 = bSlotPos ns 1 := by
            have h1 : blockColor ns ((embB pA).val.get idx).1 = 1 := by
              rcases hcol : blockColor ns ((embB pA).val.get idx).1 with ⟨_ | _ | _, hlt⟩
              · exact absurd (Fin.ext (congrArg Fin.val hcol)) hj
              · rfl
              · omega
            unfold blockColor at h1
            have hex : ∃ s : Fin 2, bSlotPos ns s = ((embB pA).val.get idx).1 := by
              by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
            obtain ⟨s, hs⟩ := hex
            rcases s with ⟨_ | _ | _, hlt⟩
            · left; exact hs.symm
            · right; exact hs.symm
            · omega
          rcases hb with h | h <;> rw [h]
          · rw [hembB_partner_B0]; simp [blockColor]
          · rw [hembB_partner_B1]; simp [blockColor]
      have hembB_conn : ∀ pA, hasConnectedBGraph ns (embB pA) := by
        intro pA
        have hb_mem : (bSlotPos ns 0, bSlotPos ns 1) ∈ bChordsOf ns (embB pA) := by
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, by simp [blockColor]⟩
          rw [mem_pairing_iff_pairPartner]
          exact ⟨bSlotPos_strictMono ns (by decide), hembB_partner_B0 pA⟩
        have hb_eq : bChordsOf ns (embB pA) = {(bSlotPos ns 0, bSlotPos ns 1)} := by
          ext ⟨u, v⟩
          simp only [bChordsOf, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hmem, hu1⟩
            obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner _ u v).mp hmem
            have hex : ∃ s : Fin 2, bSlotPos ns s = u := by
              unfold blockColor at hu1; by_contra hno; rw [if_neg hno] at hu1; exact absurd hu1 (by decide)
            obtain ⟨s, rfl⟩ := hex
            rcases s with ⟨_ | _ | _, hlt'⟩
            · exact Prod.ext rfl (by rw [← hpar, show (⟨0, hlt'⟩ : Fin 2) = 0 from rfl, hembB_partner_B0])
            · rw [show (⟨1, hlt'⟩ : Fin 2) = 1 from rfl, hembB_partner_B1] at hpar
              rw [show (⟨1, hlt'⟩ : Fin 2) = 1 from rfl] at hlt
              exact absurd (hpar ▸ hlt) (not_lt.mpr (bSlotPos_strictMono ns (by decide : (0 : Fin 2) < 1)).le)
            · omega
          · intro heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1, by simp [blockColor]⟩
        unfold hasConnectedBGraph chordGraphConnected
        rw [hb_eq]
        exact ⟨Finset.singleton_nonempty _, fun e he f hf => by
          rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf]⟩
      have hembB_surj : ∀ p : SynchronizedPairing (blockWordLen ns),
          synchronizedPairMatches p (blockColor ns) → ∃ pA, embB pA = p := by
        intro p hmatch
        let pAInv : FpfInvolution (∑ i : Fin 2, ns i) :=
            ⟨fun t =>
              have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
                rw [pairPartner_matches p _ hmatch, blockColor_aEmb]
              Classical.choose (exists_aEmb_of_blockColor_zero ns h0),
             by
              intro t
              have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
                rw [pairPartner_matches p _ hmatch, blockColor_aEmb]
              set t₁ := Classical.choose (exists_aEmb_of_blockColor_zero ns h0)
              have ht₁ : aEmb ns t₁ = pairPartner p (aEmb ns t) :=
                Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
              have h0' : blockColor ns (pairPartner p (aEmb ns t₁)) = 0 := by
                rw [pairPartner_matches p _ hmatch, blockColor_aEmb]
              apply (aEmb ns).injective
              rw [Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0'), ht₁, pairPartner_involutive],
             by
              intro t heq
              have h0 : blockColor ns (pairPartner p (aEmb ns t)) = 0 := by
                rw [pairPartner_matches p _ hmatch, blockColor_aEmb]
              have heq' : Classical.choose (exists_aEmb_of_blockColor_zero ns h0) = t := heq
              have ht₁ := Classical.choose_spec (exists_aEmb_of_blockColor_zero ns h0)
              rw [heq'] at ht₁; exact pairPartner_ne p _ ht₁.symm⟩
        let pA : SynchronizedPairing (∑ i : Fin 2, ns i) := (pairPartnerEquiv _).symm pAInv
        refine ⟨pA, (pairPartnerEquiv _).injective (Subtype.ext (funext fun j => ?_))⟩
        change pairPartner (embB pA) j = pairPartner p j
        by_cases hj : blockColor ns j = 0
        · obtain ⟨t, rfl⟩ := exists_aEmb_of_blockColor_zero ns hj
          rw [hembB_partner_A]
          have h := congrFun (congrArg Subtype.val ((pairPartnerEquiv _).apply_symm_apply pAInv)) t
          change pairPartner pA t = pAInv.val t at h
          rw [h]; exact Classical.choose_spec (exists_aEmb_of_blockColor_zero ns
            (by rw [pairPartner_matches p _ hmatch, blockColor_aEmb]))
        · have hb : j = bSlotPos ns 0 ∨ j = bSlotPos ns 1 := by
            have h1 : blockColor ns j = 1 := by
              rcases hcol : blockColor ns j with ⟨_ | _ | _, hlt⟩
              · exact absurd (Fin.ext (congrArg Fin.val hcol)) hj
              · rfl
              · omega
            unfold blockColor at h1
            have hex : ∃ s : Fin 2, bSlotPos ns s = j := by
              by_contra hno; rw [if_neg hno] at h1; exact absurd h1 (by decide)
            obtain ⟨s, hs⟩ := hex
            rcases s with ⟨_ | _ | _, hlt⟩
            · left; exact hs.symm
            · right; exact hs.symm
            · omega
          rcases hb with rfl | rfl
          · rw [hembB_partner_B0, hBpair p hmatch]
          · rw [hembB_partner_B1, ← hBpair p hmatch, pairPartner_involutive]
      have hembB_noIntra : ∀ pA, noIntraSlotA ns (embB pA) ↔
          noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) := by
        intro pA
        constructor
        · intro hno e he
          have he' := (castPairing_val_mem hN_eq.symm pA e).mp he
          obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner pA _ _).mp he'
          have hmem : (aEmb ns (e.1.cast hN_eq), aEmb ns (e.2.cast hN_eq)) ∈ (embB pA).val :=
            (mem_pairing_iff_pairPartner _ _ _).mpr ⟨(aEmb ns).strictMono hlt, by rw [hembB_partner_A, hpar]⟩
          have hne := hno _ hmem (blockColor_aEmb ns _)
          intro heq; apply hne; apply Fin.ext; rw [blockSlotOf_aEmb, blockSlotOf_aEmb]; simpa using heq
        · intro hno e he he0
          obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner _ e.1 e.2).mp he
          have he2_0 : blockColor ns e.2 = 0 := by
            rw [← hpar, pairPartner_matches _ _ (hembB_match pA), he0]
          obtain ⟨t₁, ht₁⟩ := exists_aEmb_of_blockColor_zero ns he0
          obtain ⟨t₂, ht₂⟩ := exists_aEmb_of_blockColor_zero ns he2_0
          have heA : (t₁.cast hN_eq.symm, t₂.cast hN_eq.symm) ∈ (castPairing hN_eq.symm pA).val := by
            rw [castPairing_val_mem, mem_pairing_iff_pairPartner]
            refine ⟨(aEmb ns).strictMono.lt_iff_lt.mp (by simpa [ht₁, ht₂] using hlt), ?_⟩
            apply (aEmb ns).injective
            simpa [ht₁, ht₂, ← hembB_partner_A] using hpar
          have hne := hno _ heA
          intro heq; apply hne
          simpa [← ht₁, ← ht₂, blockSlotOf_aEmb] using congrArg Fin.val heq
      -- Exact weight identity for `p = embB pA` when `noIntraSlotA ns (embB pA)`:
      -- `blockPairingWeight q ns (embB pA) = (q^2)^m * pureACrossingWeight q pA`!
      have hembB_weight : ∀ pA, noIntraSlotA ns (embB pA) →
          blockPairingWeight q ns (embB pA) =
            (q ^ 2) ^ m * ∏ e ∈ pA.val.toFinset, ∏ f ∈ pA.val.toFinset,
              if replicaOrientedCrossing e f then q else 1 := by
        intro pA hno
        let eB : Fin (blockWordLen ns) × Fin (blockWordLen ns) := (bSlotPos ns 0, bSlotPos ns 1)
        let fEmb (e : Fin (∑ i : Fin 2, ns i) × Fin (∑ i : Fin 2, ns i)) := (aEmb ns e.1, aEmb ns e.2)
        have hfEmb_inj : Function.Injective fEmb := fun e₁ e₂ h =>
          Prod.ext ((aEmb ns).injective (congrArg Prod.fst h)) ((aEmb ns).injective (congrArg Prod.snd h))
        have hS_eq : (embB pA).val.toFinset = insert eB (pA.val.toFinset.image fEmb) := by
          ext ⟨u, v⟩
          simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_image, Prod.exists, eB, fEmb]
          constructor
          · intro huv
            obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner _ u v).mp huv
            by_cases hu0 : blockColor ns u = 0
            · right
              have hv0 : blockColor ns v = 0 := by rw [← hpar, pairPartner_matches _ _ (hembB_match pA), hu0]
              obtain ⟨t₁, rfl⟩ := exists_aEmb_of_blockColor_zero ns hu0
              obtain ⟨t₂, rfl⟩ := exists_aEmb_of_blockColor_zero ns hv0
              exact ⟨t₁, t₂, (mem_pairing_iff_pairPartner pA t₁ t₂).mpr
                ⟨(aEmb ns).strictMono.lt_iff_lt.mp hlt, (aEmb ns).injective (by rw [← hembB_partner_A, hpar])⟩, rfl⟩
            · left
              have h1 : blockColor ns u = 1 := by
                rcases hcol : blockColor ns u with ⟨_ | _ | _, hlt'⟩
                · exact absurd (Fin.ext (congrArg Fin.val hcol)) hu0
                · rfl
                · omega
              unfold blockColor at h1
              have hex : ∃ s : Fin 2, bSlotPos ns s = u := by
                by_contra hno'; rw [if_neg hno'] at h1; exact absurd h1 (by decide)
              obtain ⟨s, rfl⟩ := hex
              rcases s with ⟨_ | _ | _, hlt'⟩
              · exact Prod.ext rfl (by rw [← hpar, show (⟨0, hlt'⟩ : Fin 2) = 0 from rfl, hembB_partner_B0])
              · rw [show (⟨1, hlt'⟩ : Fin 2) = 1 from rfl, hembB_partner_B1] at hpar
                rw [show (⟨1, hlt'⟩ : Fin 2) = 1 from rfl] at hlt
                exact absurd (hpar ▸ hlt) (not_lt.mpr (bSlotPos_strictMono ns (by decide : (0 : Fin 2) < 1)).le)
              · omega
          · rintro (heq | ⟨t₁, t₂, ht, heq⟩)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact (mem_pairing_iff_pairPartner _ _ _).mpr ⟨bSlotPos_strictMono ns (by decide), hembB_partner_B0 pA⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨hlt, hpar⟩ := (mem_pairing_iff_pairPartner pA t₁ t₂).mp ht
              exact (mem_pairing_iff_pairPartner _ _ _).mpr ⟨(aEmb ns).strictMono hlt, by rw [hembB_partner_A, hpar]⟩
        have heB_not : eB ∉ pA.val.toFinset.image fEmb := by
          intro hm
          obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
          have h0 : blockColor ns (bSlotPos ns 0) = 0 := by
            have := congrArg Prod.fst heq; dsimp only [fEmb, eB] at this; rw [← this]; exact blockColor_aEmb ns e.1
          simp [blockColor] at h0
        -- Every `A`-chord `fEmb e` has `(fEmb e).1.val < m < (fEmb e).2.val < m + 1 + n`, so `replicaOrientedCrossing (fEmb e) eB` holds!
        have hcross_A_B : ∀ e ∈ pA.val.toFinset,
            replicaOrientedCrossing (fEmb e) eB ∧ ¬ replicaOrientedCrossing eB (fEmb e) := by
          intro e he
          have he_mem : fEmb e ∈ (embB pA).val := by
            rw [← List.mem_toFinset, hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem fEmb he)
          have hlt := mem_pairing_lt (embB pA) he_mem
          have h10 : blockColor ns (fEmb e).1 = 0 := blockColor_aEmb ns e.1
          have h20 : blockColor ns (fEmb e).2 = 0 := blockColor_aEmb ns e.2
          have hne := hno (fEmb e) he_mem h10
          have hs1_lt_s2 : blockSlotOf ns (fEmb e).1 = 0 ∧ blockSlotOf ns (fEmb e).2 = 1 := by
            rcases h1 : blockSlotOf ns (fEmb e).1 with ⟨v1, hv1⟩
            rcases h2 : blockSlotOf ns (fEmb e).2 with ⟨v2, hv2⟩
            have h1' : blockSlotOf ns (fEmb e).1 = ⟨v1, hv1⟩ := h1
            have h2' : blockSlotOf ns (fEmb e).2 = ⟨v2, hv2⟩ := h2
            interval_cases v1 <;> interval_cases v2
            · exact absurd (h1'.trans h2'.symm) hne
            · exact ⟨rfl, rfl⟩
            · have hm1 := (hslot_of_val _ h10).2.mp h1'
              have hm2 := (hslot_of_val _ h20).1.mp h2'
              have : (fEmb e).1.val < (fEmb e).2.val := hlt
              omega
            · exact absurd (h1'.trans h2'.symm) hne
          have h1lt : (fEmb e).1.val < m := (hslot_of_val _ h10).1.mp hs1_lt_s2.1
          have h2gt : m < (fEmb e).2.val := (hslot_of_val _ h20).2.mp hs1_lt_s2.2
          have h2lt : (fEmb e).2.val < m + 1 + n := by
            have hle := (fEmb e).2.isLt
            have hne1 : (fEmb e).2.val ≠ m + 1 + n := fun h => by
              have : (fEmb e).2 = bSlotPos ns 1 := Fin.ext (h.trans hb1_val.symm)
              rw [this] at h20; simp [blockColor] at h20
            omega
          constructor
          · unfold replicaOrientedCrossing eB
            exact ⟨Fin.lt_def.mpr (by dsimp only; rw [hb0_val]; exact h1lt),
              Fin.lt_def.mpr (by dsimp only; rw [hb0_val]; exact h2gt),
              Fin.lt_def.mpr (by dsimp only; rw [hb1_val]; exact h2lt)⟩
          · intro hcr; unfold replicaOrientedCrossing eB at hcr
            have : (bSlotPos ns 0).val < (fEmb e).1.val := hcr.1; omega
        have hpA_card : pA.val.toFinset.card = m := by
          have hnodup : pA.val.Nodup :=
            (replica_pairings_ordered _ (replica_finRange_pairwise_lt _) pA.val pA.property).2.imp
              fun {x y} (h : x.1 < y.1) (heq : x = y) => lt_irrefl x.1 (heq ▸ h)
          rw [List.toFinset_card_of_nodup hnodup]
          have hcard := Fintype.card_congr (replicaPairingEndpoints pA.val pA.property)
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
          have hcard2 : pA.val.length * 2 = m + n := hcard.trans hN
          omega
        unfold blockPairingWeight
        rw [hS_eq, Finset.prod_insert heB_not]
        have hB_row : (∏ f ∈ insert eB (pA.val.toFinset.image fEmb),
            if replicaOrientedCrossing eB f then nativeQ q (blockColor ns eB.1) (blockColor ns f.1) else 1) = 1 := by
          rw [Finset.prod_insert heB_not]
          have hself : ¬ replicaOrientedCrossing eB eB := fun h => lt_irrefl _ h.1
          rw [if_neg hself, one_mul]
          refine Finset.prod_eq_one fun f hf => ?_
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
          rw [if_neg (hcross_A_B e he).2]
        rw [hB_row, one_mul, Finset.prod_image (fun _ _ _ _ h => hfEmb_inj h)]
        have hA_rows : ∀ e ∈ pA.val.toFinset,
            (∏ f ∈ insert eB (pA.val.toFinset.image fEmb),
              if replicaOrientedCrossing (fEmb e) f then
                nativeQ q (blockColor ns (fEmb e).1) (blockColor ns f.1)
              else 1) =
            q ^ 2 * ∏ f ∈ pA.val.toFinset, if replicaOrientedCrossing e f then q else 1 := by
          intro e he
          rw [Finset.prod_insert heB_not, if_pos (hcross_A_B e he).1]
          have hqAB : nativeQ q (blockColor ns (fEmb e).1) (blockColor ns eB.1) = q ^ 2 := by
            rw [blockColor_aEmb]; simp [eB, blockColor, nativeQ]
          rw [hqAB, Finset.prod_image (fun _ _ _ _ h => hfEmb_inj h)]
          congr 1
          refine Finset.prod_congr rfl fun f _ => ?_
          have hcr : replicaOrientedCrossing (fEmb e) (fEmb f) ↔ replicaOrientedCrossing e f := by
            simp only [fEmb, replicaOrientedCrossing, OrderEmbedding.lt_iff_lt]
          rw [if_congr hcr rfl rfl]
          split_ifs
          · rw [blockColor_aEmb, blockColor_aEmb]; rfl
          · rfl
        rw [Finset.prod_congr rfl hA_rows, Finset.prod_mul_distrib, Finset.prod_const, hpA_card]
      -- Now match the sums over `SynchronizedPairing (blockWordLen ns)` and `SynchronizedPairing (∑ i, ns i)`!
      unfold connectedBCoeff
      rw [← List.sum_toFinset _ hnodup_all]
      have himg_sum : (∑ p ∈ (replicaPairings (List.finRange (blockWordLen ns))).attach.toFinset,
          if synchronizedPairMatches p (blockColor ns) ∧ noIntraSlotA ns p ∧ hasConnectedBGraph ns p then
            blockPairingWeight q ns p else 0) =
          ∑ pA ∈ (replicaPairings (List.finRange (∑ i : Fin 2, ns i))).attach.toFinset,
            if noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) then
              (q ^ 2) ^ m * ∏ e ∈ pA.val.toFinset, ∏ f ∈ pA.val.toFinset,
                if replicaOrientedCrossing e f then q else 1
            else 0 := by
        have himg_sub : ((replicaPairings (List.finRange (∑ i : Fin 2, ns i))).attach.toFinset).image embB ⊆
            (replicaPairings (List.finRange (blockWordLen ns))).attach.toFinset := by
          intro p _; exact List.mem_toFinset.mpr (List.mem_attach _ _)
        rw [← Finset.sum_subset himg_sub]
        · rw [Finset.sum_image (fun _ _ _ _ h => hembB_inj h)]
          refine Finset.sum_congr rfl fun pA _ => ?_
          have hiff : (synchronizedPairMatches (embB pA) (blockColor ns) ∧
              noIntraSlotA ns (embB pA) ∧ hasConnectedBGraph ns (embB pA)) ↔
              noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) := by
            simp only [hembB_match pA, hembB_conn pA, true_and, and_true, hembB_noIntra pA]
          by_cases hno : noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA)
          · rw [if_pos (hiff.mpr hno), if_pos hno]
            exact hembB_weight pA ((hembB_noIntra pA).mpr hno)
          · rw [if_neg (mt hiff.mp hno), if_neg hno]
        · intro p _ hnot
          rw [if_neg]
          rintro ⟨hmatch, _, _⟩
          obtain ⟨pA, rfl⟩ := hembB_surj p hmatch
          exact hnot (Finset.mem_image_of_mem embB (List.mem_toFinset.mpr (List.mem_attach _ _)))
      rw [himg_sum]
      have hfactor : (∑ pA ∈ (replicaPairings (List.finRange (∑ i : Fin 2, ns i))).attach.toFinset,
          if noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) then
            (q ^ 2) ^ m * ∏ e ∈ pA.val.toFinset, ∏ f ∈ pA.val.toFinset,
              if replicaOrientedCrossing e f then q else 1
          else 0) =
          (q ^ 2) ^ m * ∑ pA ∈ (replicaPairings (List.finRange (∑ i : Fin 2, ns i))).attach.toFinset,
            if noIntraBlockList (List.ofFn ns) (castPairing hN_eq.symm pA) then
              ∏ e ∈ pA.val.toFinset, ∏ f ∈ pA.val.toFinset,
                if replicaOrientedCrossing e f then q else 1
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun pA _ => by split_ifs <;> ring
      rw [hfactor]
      congr 1
      rw [List.sum_toFinset _ hnodup_N]
      unfold pureABlockWickSum
      symm
      refine castPairing_sum hN_eq _ _ fun p => ?_
      have hcast_back : castPairing hN_eq.symm (castPairing hN_eq p) = p := by
        have aux : ∀ {m₁ m₂ : ℕ} (heq : m₁ = m₂) (q' : SynchronizedPairing m₁),
            castPairing heq.symm (castPairing heq q') = q' := fun heq q' => by subst heq; rfl
        exact aux hN_eq p
      rw [hcast_back]
      split_ifs
      · exact castPairing_crW q hN_eq p
      · rfl
    -- Now evaluate `pureABlockWickSum q (List.ofFn ns) = qFact q m` via `synchronizedTrace_qHermite_orthog`!
    have hpure_eq : pureABlockWickSum q (List.ofFn ns) = qFact q m := by
      rw [← synchronizedTrace_pureAProduct_eq_blockWick q (List.ofFn ns)]
      have hlist : ((List.ofFn ns).map fun n => qHermiteAlg (c := 2) q n).prod =
          qHermiteAlg (c := 2) q m * qHermiteAlg (c := 2) q m := by
        have hfn : List.ofFn ns = [m, m] := by
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
          exact congrArg (List.cons m) (congrArg (fun x => [x]) hmn.symm)
        rw [hfn]; simp
      rw [hlist]
      have horth := synchronizedTrace_qHermite_orthog (c := 2) (nativeQ q) q rfl m m
      simpa using horth
    unfold connectedBNormCoeff
    rw [hconn_eq, hpure_eq, Fin.prod_univ_two]
    have hfm : 0 < qFact q m := qFact_pos hq0.le m
    have hden : Real.sqrt (qFact q (ns 0)) * Real.sqrt (qFact q (ns 1)) = qFact q m := by
      change Real.sqrt (qFact q m) * Real.sqrt (qFact q n) = qFact q m
      rw [← hmn, Real.mul_self_sqrt hfm.le]
    rw [hden, mul_div_cancel_right₀ _ hfm.ne']
  · -- `m ≠ n`: no matching intra-slot-free pairing exists!
    rw [if_neg hmn]
    unfold connectedBNormCoeff
    have hzero : connectedBCoeff q ns = 0 := by
      unfold connectedBCoeff
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      rw [if_neg]; rintro ⟨hmatch, hno, _⟩
      -- Every `A` in slot 0 pairs to an `A` in slot 1, so `m = n`, contradiction!
      let S0 : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => j.val < m
      let S1 : Finset (Fin (blockWordLen ns)) := Finset.univ.filter fun j => m < j.val ∧ j.val < m + 1 + n
      have hS0_card : S0.card = m := by
        have heq : S0.card = (Finset.range m).card := by
          refine Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
        rw [heq, Finset.card_range]
      have hS1_card : S1.card = n := by
        have heq : S1.card = (Finset.range n).card := by
          refine Finset.card_bij (fun j _ => j.val - (m + 1))
            (fun j hj => by dsimp only; have := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega))
            (fun j₁ hj₁ j₂ hj₂ h => by
              dsimp only at h
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega))
            (fun r hr => ⟨⟨m + 1 + r, by have := Finset.mem_range.mp hr; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩,
              by dsimp only; omega⟩)
        rw [heq, Finset.card_range]
      have hcard_eq : S0.card = S1.card := by
        refine Finset.card_bij (fun j _ => pairPartner p j) ?_ ?_ ?_
        · intro j hj
          have hjm : j.val < m := (Finset.mem_filter.mp hj).2
          have hj0 : blockColor ns j = 0 := by
            unfold blockColor; rw [if_neg]; rintro ⟨s, hs⟩
            rcases s with ⟨_ | _ | _, hlt⟩
            · have := congrArg Fin.val hs; rw [show (⟨0, hlt⟩ : Fin 2) = 0 from rfl, hb0_val] at this; omega
            · have := congrArg Fin.val hs; rw [show (⟨1, hlt⟩ : Fin 2) = 1 from rfl, hb1_val] at this; omega
            · omega
          have hp0 : blockColor ns (pairPartner p j) = 0 := by rw [pairPartner_matches p _ hmatch, hj0]
          have hne_slot : blockSlotOf ns j ≠ blockSlotOf ns (pairPartner p j) := by
            by_cases hlt : j < pairPartner p j
            · exact hno (j, pairPartner p j) ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hlt, rfl⟩) hj0
            · have hgt : pairPartner p j < j := lt_of_le_of_ne (not_lt.mp hlt) (pairPartner_ne p j)
              exact Ne.symm (hno (pairPartner p j, j)
                ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hgt, pairPartner_involutive p j⟩) hp0)
          have hs0 : blockSlotOf ns j = 0 := (hslot_of_val j hj0).1.mpr hjm
          have hs1 : blockSlotOf ns (pairPartner p j) = 1 := by
            rcases h' : blockSlotOf ns (pairPartner p j) with ⟨_ | _ | _, hlt⟩
            · exact absurd (hs0.trans (Fin.ext (congrArg Fin.val h')).symm) hne_slot
            · rfl
            · omega
          have hgt_m : m < (pairPartner p j).val := (hslot_of_val _ hp0).2.mp hs1
          have hne_end : (pairPartner p j).val ≠ m + 1 + n := fun h => by
            have : pairPartner p j = bSlotPos ns 1 := Fin.ext (h.trans hb1_val.symm)
            rw [this] at hp0; simp [blockColor] at hp0
          have hlt_end : (pairPartner p j).val < m + 1 + n := by
            have := (pairPartner p j).isLt; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_m, hlt_end⟩
        · intro j₁ _ j₂ _ h
          dsimp only at h
          rw [← pairPartner_involutive p j₁, ← pairPartner_involutive p j₂, h]
        · intro j hj
          obtain ⟨hjm, hjend⟩ := (Finset.mem_filter.mp hj).2
          have hj0 : blockColor ns j = 0 := by
            unfold blockColor; rw [if_neg]; rintro ⟨s, hs⟩
            rcases s with ⟨_ | _ | _, hlt⟩
            · have := congrArg Fin.val hs; rw [show (⟨0, hlt⟩ : Fin 2) = 0 from rfl, hb0_val] at this; omega
            · have := congrArg Fin.val hs; rw [show (⟨1, hlt⟩ : Fin 2) = 1 from rfl, hb1_val] at this; omega
            · omega
          have hp0 : blockColor ns (pairPartner p j) = 0 := by rw [pairPartner_matches p _ hmatch, hj0]
          have hne_slot : blockSlotOf ns j ≠ blockSlotOf ns (pairPartner p j) := by
            by_cases hlt : j < pairPartner p j
            · exact hno (j, pairPartner p j) ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hlt, rfl⟩) hj0
            · have hgt : pairPartner p j < j := lt_of_le_of_ne (not_lt.mp hlt) (pairPartner_ne p j)
              exact Ne.symm (hno (pairPartner p j, j)
                ((mem_pairing_iff_pairPartner p _ _).mpr ⟨hgt, pairPartner_involutive p j⟩) hp0)
          have hs1 : blockSlotOf ns j = 1 := (hslot_of_val j hj0).2.mpr hjm
          have hs0 : blockSlotOf ns (pairPartner p j) = 0 := by
            rcases h' : blockSlotOf ns (pairPartner p j) with ⟨_ | _ | _, hlt⟩
            · rfl
            · exact absurd (hs1.trans (Fin.ext (congrArg Fin.val h')).symm) hne_slot
            · omega
          exact ⟨pairPartner p j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hslot_of_val _ hp0).1.mp hs0⟩,
            pairPartner_involutive p j⟩
      rw [hS0_card, hS1_card] at hcard_eq
      exact hmn hcard_eq
    rw [hzero, zero_div]

/-- Spatial Lipschitz bound for `orthoQHermite lam n` on `[-a, a]`, directly from
`WallSwapTransport.realHermite_lipschitz`. -/
theorem orthoQHermite_lipschitz {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hx₂ : x₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |orthoQHermite lam n x₁ - orthoQHermite lam n x₂| ≤
      ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
  unfold orthoQHermite
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle1 : Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (qPochPrefix_le_one hl n)
  calc Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) *
        |realHermite lam n x₁ - realHermite lam n x₂|
      ≤ 1 * |realHermite lam n x₁ - realHermite lam n x₂| :=
        mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ = |realHermite lam n x₁ - realHermite lam n x₂| := one_mul _
    _ ≤ ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| :=
        realHermite_lipschitz hl n hx₁ hx₂

/-- Helper: product summability of `ns : Fin k → ℕ ↦ ∏ i, f (ns i)` for nonnegative summable `f`. -/
theorem summable_pi_prod_nonneg {k : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf_sum : Summable f) :
    Summable (fun ns : Fin k → ℕ => ∏ i : Fin k, f (ns i)) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ m ihm =>
    have hprod := hf_sum.mul_of_nonneg ihm hf_nn fun _ => Finset.prod_nonneg fun _ _ => hf_nn _
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).summable_iff]
    refine hprod.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem tsum_pi_prod_nonneg {k : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf_sum : Summable f) :
    (∑' ns : Fin k → ℕ, ∏ i : Fin k, f (ns i)) = (∑' n : ℕ, f n) ^ k := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have hprod := hf_sum.mul_of_nonneg (summable_pi_prod_nonneg (k := m) hf_nn hf_sum)
      hf_nn fun _ => Finset.prod_nonneg fun _ _ => hf_nn _
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq]
    have hcongr : (∑' p : ℕ × (Fin m → ℕ),
        ∏ i : Fin (m + 1), f ((Fin.consEquiv (fun _ : Fin (m + 1) => ℕ) p) i)) =
        ∑' p : ℕ × (Fin m → ℕ), f p.1 * ∏ i : Fin m, f (p.2 i) := by
      refine tsum_congr fun p => ?_
      simp [Fin.prod_univ_succ]
    rw [hcongr, Summable.tsum_prod' hprod fun a => (summable_pi_prod_nonneg (k := m) hf_nn hf_sum).mul_left (f a)]
    simp_rw [tsum_mul_left, tsum_mul_right, ihm, pow_succ']

/-- Summability of `n ↦ (n + 1)^p * r^n` for `0 ≤ r < 1` and any `p : ℕ`. -/
theorem summable_add_one_pow_mul_geom_nat (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * r ^ n) := by
  simpa using summable_add_one_pow_mul_geom p hr0 hr1

/-- Analytic native connected `B`-cumulant density `c_k^B(x_0, ..., x_{k-1})` defined by its
absolutely convergent `q`-Hermite tensor expansion. -/
def nativeBCumulantDensity {lam : ℝ} (hl : 0 < lam) {k : ℕ} (xs : Fin k → ℝ) : ℝ :=
  ∑' ns : Fin k → ℕ, connectedBNormCoeff hl ns * ∏ i : Fin k, orthoQHermite lam (ns i) (xs i)

/-- Explicit uniform sup-norm bound constant for `nativeBCumulantDensity`. -/
def nativeBCumulantBound (lam : ℝ) (k : ℕ) : ℝ :=
  (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (canonicalHeatQ lam) ^ n) ^ k

/-- Explicit coordinatewise Lipschitz constant for `nativeBCumulantDensity`. -/
def nativeBCumulantLip (lam : ℝ) (k : ℕ) : ℝ :=
  (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
    (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * (canonicalHeatQ lam) ^ n) ^ k

theorem nativeBCumulantDensity_summable {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Summable (fun ns : Fin k → ℕ =>
      connectedBNormCoeff hl ns * ∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hf : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * q ^ n) :=
    summable_add_one_pow_mul_geom_nat 2 hq0.le hq1
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i))) :=
    (summable_pi_prod_nonneg (fun _ => by positivity) hf).mul_left _
  refine Summable.of_norm_bounded hmaj fun ns => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have h1 := connectedBNormCoeff_abs_le hl ns
  have h2 : (∏ i : Fin k, |orthoQHermite lam (ns i) (xs i)|) ≤
      (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
    calc ∏ i : Fin k, |orthoQHermite lam (ns i) (xs i)|
        ≤ ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ns i) (hxs i)
      _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
  have hmul := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hrew : ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * q ^ (∑ i : Fin k, ns i) *
        ∏ i : Fin k, ((ns i : ℝ) + 1)) *
      ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) =
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i)) := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    have hpow2 : (qHermiteConst lam) ^ (2 * k) = (qHermiteConst lam) ^ k * (qHermiteConst lam) ^ k := by
      rw [two_mul, pow_add]
    have hsq : (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) =
        (∏ i : Fin k, ((ns i : ℝ) + 1)) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => sq _
    rw [hpow2, hsq]; ring
  exact hmul.trans_eq hrew

theorem nativeBCumulantDensity_abs_le {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |nativeBCumulantDensity hl xs| ≤ nativeBCumulantBound lam k := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hf : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * q ^ n) :=
    summable_add_one_pow_mul_geom_nat 2 hq0.le hq1
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i))) :=
    (summable_pi_prod_nonneg (fun _ => by positivity) hf).mul_left _
  have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
  have hle : |nativeBCumulantDensity hl xs| ≤
      ∑' ns : Fin k → ℕ, (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i)) := by
    unfold nativeBCumulantDensity
    calc |∑' ns : Fin k → ℕ, connectedBNormCoeff hl ns * ∏ i : Fin k, orthoQHermite lam (ns i) (xs i)|
        ≤ ∑' ns : Fin k → ℕ, |connectedBNormCoeff hl ns * ∏ i : Fin k, orthoQHermite lam (ns i) (xs i)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (nativeBCumulantDensity_summable hl hxs).norm
      _ ≤ ∑' ns : Fin k → ℕ, (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
            ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i)) := by
          refine (nativeBCumulantDensity_summable hl hxs).abs.tsum_le_tsum (fun ns => ?_) hmaj
          rw [abs_mul, Finset.abs_prod]
          have h1 := connectedBNormCoeff_abs_le hl ns
          have h2 : (∏ i : Fin k, |orthoQHermite lam (ns i) (xs i)|) ≤
              (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
            calc ∏ i : Fin k, |orthoQHermite lam (ns i) (xs i)|
                ≤ ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) :=
                  Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ns i) (hxs i)
              _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          have hqC_nn : 0 ≤ qHermiteConst lam := (qHermiteConst_pos hl).le
          have hmul := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          have hrew : ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * q ^ (∑ i : Fin k, ns i) *
                ∏ i : Fin k, ((ns i : ℝ) + 1)) *
              ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) =
              (doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) *
                ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 2 * q ^ (ns i)) := by
            rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
            have hpow2 : (qHermiteConst lam) ^ (2 * k) = (qHermiteConst lam) ^ k * (qHermiteConst lam) ^ k := by
              rw [two_mul, pow_add]
            have hsq : (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) =
                (∏ i : Fin k, ((ns i : ℝ) + 1)) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
              rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => sq _
            rw [hpow2, hsq]; ring
          exact hmul.trans_eq hrew
  rw [tsum_mul_left, tsum_pi_prod_nonneg (fun _ => by positivity) hf] at hle
  exact hle

/-- Coordinatewise Lipschitz bound for `nativeBCumulantDensity` on `[-a, a]^k`. -/
theorem nativeBCumulantDensity_lipschitz {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    {xs ys : Fin k → ℝ}
    (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hys : ∀ i : Fin k, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |nativeBCumulantDensity hl xs - nativeBCumulantDensity hl ys| ≤
      nativeBCumulantLip lam k * ∑ i : Fin k, |xs i - ys i| := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let B := canonicalHeatPochhammer lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hqC_ge1 : 1 ≤ qHermiteConst lam := by
    have h1 := orthoQHermite_abs_le hl 0 ⟨by linarith, ha.le⟩
    rw [orthoQHermite_zero] at h1; norm_num at h1; exact h1
  -- Telescope product difference `|∏_i f_i(x_i) - ∏_i f_i(y_i)| ≤ ∑_j |f_j(x_j) - f_j(y_j)| ∏_{i≠j} max(|f_i(x_i)|,|f_i(y_i)|)`
  have hprod_diff : ∀ (ns : Fin k → ℕ),
      |(∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) -
        (∏ i : Fin k, orthoQHermite lam (ns i) (ys i))| ≤
      ((qHermiteConst lam) ^ k * (a * B ^ 3)⁻¹ * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) *
        ∑ i : Fin k, |xs i - ys i| := by
    intro ns
    have htele : ∀ (S : Finset (Fin k)),
        |(∏ i ∈ S, orthoQHermite lam (ns i) (xs i)) - (∏ i ∈ S, orthoQHermite lam (ns i) (ys i))| ≤
        ∑ j ∈ S, |orthoQHermite lam (ns j) (xs j) - orthoQHermite lam (ns j) (ys j)| *
          ∏ i ∈ S.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert r T hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.sum_insert hr]
        have hsplit : orthoQHermite lam (ns r) (xs r) * (∏ i ∈ T, orthoQHermite lam (ns i) (xs i)) -
            orthoQHermite lam (ns r) (ys r) * (∏ i ∈ T, orthoQHermite lam (ns i) (ys i)) =
            (orthoQHermite lam (ns r) (xs r) - orthoQHermite lam (ns r) (ys r)) *
              (∏ i ∈ T, orthoQHermite lam (ns i) (xs i)) +
            orthoQHermite lam (ns r) (ys r) *
              ((∏ i ∈ T, orthoQHermite lam (ns i) (xs i)) - (∏ i ∈ T, orthoQHermite lam (ns i) (ys i))) := by
          ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, Finset.erase_insert hr, Finset.abs_prod]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ns i) (hxs i))
            (abs_nonneg _)
        · rw [abs_mul]
          calc |orthoQHermite lam (ns r) (ys r)| *
                |(∏ i ∈ T, orthoQHermite lam (ns i) (xs i)) - (∏ i ∈ T, orthoQHermite lam (ns i) (ys i))|
              ≤ (qHermiteConst lam * ((ns r : ℝ) + 1)) *
                  ∑ j ∈ T, |orthoQHermite lam (ns j) (xs j) - orthoQHermite lam (ns j) (ys j)| *
                    ∏ i ∈ T.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1)) :=
                mul_le_mul (orthoQHermite_abs_le hl (ns r) (hys r)) ih (abs_nonneg _) (by positivity)
            _ = ∑ j ∈ T, |orthoQHermite lam (ns j) (xs j) - orthoQHermite lam (ns j) (ys j)| *
                  ∏ i ∈ (insert r T).erase j, (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hrj : r ≠ j := fun h => hr (h ▸ hj)
                have hr_not : r ∉ T.erase j := fun h => hr (Finset.mem_of_mem_erase h)
                rw [Finset.erase_insert_of_ne hrj, Finset.prod_insert hr_not]
                ring
    refine (htele Finset.univ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hlip := orthoQHermite_lipschitz hl (ns j) (hxs j) (hys j)
    have h1 : |orthoQHermite lam (ns j) (xs j) - orthoQHermite lam (ns j) (ys j)| *
        ∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1)) ≤
        (((ns j : ℝ) + 1) ^ 3 * (a * B ^ 3)⁻¹ * |xs j - ys j|) *
        ∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3) := by
      refine mul_le_mul hlip ?_ (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (qHermiteConst_pos hl).le
      have hge1 : (1 : ℝ) ≤ (ns i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]
      have hsq : (ns i : ℝ) + 1 ≤ ((ns i : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    refine h1.trans ?_
    have hprod_all : (∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3)) *
        (qHermiteConst lam * ((ns j : ℝ) + 1) ^ 3) =
        (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3 := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ
        (fun i => qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3) (Finset.mem_univ j),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hle_qC : ((ns j : ℝ) + 1) ^ 3 ≤ qHermiteConst lam * ((ns j : ℝ) + 1) ^ 3 :=
      le_mul_of_one_le_left (by positivity) hqC_ge1
    calc (((ns j : ℝ) + 1) ^ 3 * (a * B ^ 3)⁻¹ * |xs j - ys j|) *
          ∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3)
        ≤ (qHermiteConst lam * ((ns j : ℝ) + 1) ^ 3 * (a * B ^ 3)⁻¹ * |xs j - ys j|) *
          ∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3) := by
          gcongr
      _ = ((∏ i ∈ Finset.univ.erase j, (qHermiteConst lam * ((ns i : ℝ) + 1) ^ 3)) *
            (qHermiteConst lam * ((ns j : ℝ) + 1) ^ 3)) * (a * B ^ 3)⁻¹ * |xs j - ys j| := by ring
      _ = ((qHermiteConst lam) ^ k * (a * B ^ 3)⁻¹ * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * |xs j - ys j| := by
          rw [hprod_all]; ring
  have hf4 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * q ^ n) :=
    summable_add_one_pow_mul_geom_nat 4 hq0.le hq1
  have hmaj : Summable (fun ns : Fin k → ℕ =>
      ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) * (a * B ^ 3)⁻¹ *
        ∑ i : Fin k, |xs i - ys i|) *
        ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 4 * q ^ (ns i))) :=
    (summable_pi_prod_nonneg (fun _ => by positivity) hf4).mul_left _
  have hsub_sum : Summable (fun ns : Fin k → ℕ =>
      connectedBNormCoeff hl ns * ((∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) -
        (∏ i : Fin k, orthoQHermite lam (ns i) (ys i)))) := by
    have hs := (nativeBCumulantDensity_summable hl hxs).sub (nativeBCumulantDensity_summable hl hys)
    exact hs.congr fun ns => by ring
  have hdiff_eq : nativeBCumulantDensity hl xs - nativeBCumulantDensity hl ys =
      ∑' ns : Fin k → ℕ, connectedBNormCoeff hl ns *
        ((∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) -
          (∏ i : Fin k, orthoQHermite lam (ns i) (ys i))) := by
    unfold nativeBCumulantDensity
    rw [← (nativeBCumulantDensity_summable hl hxs).tsum_sub (nativeBCumulantDensity_summable hl hys)]
    exact tsum_congr fun ns => by ring
  rw [hdiff_eq]
  calc |∑' ns : Fin k → ℕ, connectedBNormCoeff hl ns *
          ((∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) -
            (∏ i : Fin k, orthoQHermite lam (ns i) (ys i)))|
      ≤ ∑' ns : Fin k → ℕ, |connectedBNormCoeff hl ns *
          ((∏ i : Fin k, orthoQHermite lam (ns i) (xs i)) -
            (∏ i : Fin k, orthoQHermite lam (ns i) (ys i)))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_sum.norm
    _ ≤ ∑' ns : Fin k → ℕ,
          ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) * (a * B ^ 3)⁻¹ *
            ∑ i : Fin k, |xs i - ys i|) *
            ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 4 * q ^ (ns i)) := by
        refine hsub_sum.abs.tsum_le_tsum (fun ns => ?_) hmaj
        rw [abs_mul]
        have h1 := connectedBNormCoeff_abs_le hl ns
        have h2 := hprod_diff ns
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        have hrew : ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ k * q ^ (∑ i : Fin k, ns i) *
              ∏ i : Fin k, ((ns i : ℝ) + 1)) *
            (((qHermiteConst lam) ^ k * (a * B ^ 3)⁻¹ * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) *
              ∑ i : Fin k, |xs i - ys i|) =
            ((doubleFact (k - 1) : ℝ) * (qHermiteConst lam) ^ (2 * k) * (a * B ^ 3)⁻¹ *
              ∑ i : Fin k, |xs i - ys i|) *
              ∏ i : Fin k, (((ns i : ℝ) + 1) ^ 4 * q ^ (ns i)) := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
          have hpow2 : (qHermiteConst lam) ^ (2 * k) = (qHermiteConst lam) ^ k * (qHermiteConst lam) ^ k := by
            rw [two_mul, pow_add]
          have hp4 : (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 4) =
              (∏ i : Fin k, ((ns i : ℝ) + 1)) * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3 := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
          rw [hpow2, hp4]; ring
        exact hmul.trans_eq hrew
    _ = nativeBCumulantLip lam k * ∑ i : Fin k, |xs i - ys i| := by
        rw [tsum_mul_left, tsum_pi_prod_nonneg (fun _ => by positivity) hf4]
        unfold nativeBCumulantLip; dsimp only [a, B, q]; ring

/-- Odd vanishing of `nativeBCumulantDensity`: `c_k^B ≡ 0` for odd `k`. -/
theorem nativeBCumulantDensity_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : Odd k)
    (xs : Fin k → ℝ) :
    nativeBCumulantDensity hl xs = 0 := by
  unfold nativeBCumulantDensity
  have h0 : ∀ ns : Fin k → ℕ, connectedBNormCoeff hl ns = 0 := fun ns => by
    unfold connectedBNormCoeff
    rw [connectedBCoeff_odd_k_eq_zero _ hk ns, zero_div]
  simp [h0]

/-- **Exact `k = 2` Mehler identity:** `nativeBCumulantDensity hl ![x, y] = bohrMehlerKernel lam x y`
for all `x, y ∈ [-a, a]`. -/
theorem nativeBCumulantDensity_two_eq_mehler {lam : ℝ} (hl : 0 < lam) {x y : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeBCumulantDensity hl ![x, y] = bohrMehlerKernel lam x y := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  rw [← mehlerKernel_sq_eq_bohrMehlerKernel]
  unfold nativeBCumulantDensity
  -- Reindex `Fin 2 → ℕ` by `ℕ × ℕ`, collapse off-diagonal via `connectedBNormCoeff_pair`!
  let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℕ × ℕ,
      connectedBNormCoeff hl (e p) * ∏ i : Fin 2, orthoQHermite lam (e p i) (![x, y] i) =
      if p.1 = p.2 then
        (q ^ 2) ^ p.1 * canonicalQPochhammerPrefix q p.1 * realHermite lam p.1 x * realHermite lam p.1 y
      else 0 := by
    intro ⟨m, n⟩
    change connectedBNormCoeff hl ![m, n] * ∏ i : Fin 2, orthoQHermite lam (![m, n] i) (![x, y] i) = _
    rw [connectedBNormCoeff_pair hl ![m, n]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two]
    by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl, if_pos rfl]
      unfold orthoQHermite
      have hpn := canonical_q_pochhammer_prefix_pos hq0.le hq1 m
      have hsq : Real.sqrt (canonicalQPochhammerPrefix q m) * Real.sqrt (canonicalQPochhammerPrefix q m) =
          canonicalQPochhammerPrefix q m := Real.mul_self_sqrt hpn.le
      calc (q ^ 2) ^ m * (Real.sqrt (canonicalQPochhammerPrefix q m) * realHermite lam m x *
            (Real.sqrt (canonicalQPochhammerPrefix q m) * realHermite lam m y))
          = (q ^ 2) ^ m * (Real.sqrt (canonicalQPochhammerPrefix q m) *
              Real.sqrt (canonicalQPochhammerPrefix q m)) * realHermite lam m x * realHermite lam m y := by ring
        _ = (q ^ 2) ^ m * canonicalQPochhammerPrefix q m * realHermite lam m x * realHermite lam m y := by
            rw [hsq]
    · simp [hmn]
  simp_rw [hterm]
  have hsum_all : Summable (fun p : ℕ × ℕ =>
      if p.1 = p.2 then
        (q ^ 2) ^ p.1 * canonicalQPochhammerPrefix q p.1 * realHermite lam p.1 x * realHermite lam p.1 y
      else 0) := by
    have hsum_e : Summable (fun p : ℕ × ℕ =>
        connectedBNormCoeff hl (e p) * ∏ i : Fin 2, orthoQHermite lam (e p i) (![x, y] i)) :=
      (e.summable_iff).mpr (nativeBCumulantDensity_summable hl (fun i => by fin_cases i <;> simpa))
    exact hsum_e.congr hterm
  rw [Summable.tsum_prod' hsum_all (fun m => by
    refine summable_of_ne_finset_zero (s := {m}) fun n hn => ?_
    have hne : m ≠ n := Ne.symm (Finset.notMem_singleton.mp hn)
    exact if_neg hne)]
  have hinner : ∀ m : ℕ, (∑' n : ℕ,
      if m = n then
        (q ^ 2) ^ m * canonicalQPochhammerPrefix q m * realHermite lam m x * realHermite lam m y
      else 0) =
      (q ^ 2) ^ m * canonicalQPochhammerPrefix q m * realHermite lam m x * realHermite lam m y := by
    intro m
    simpa [eq_comm] using
      tsum_ite_eq m (fun _ => (q ^ 2) ^ m * canonicalQPochhammerPrefix q m * realHermite lam m x * realHermite lam m y)
  simp_rw [hinner]
  exact (mehlerKernel_eq_tsum_hermite hl (by positivity) hq2_1 hx hy).symm

end ConnectedBCumulants

end SixBirdsBH.Replica.Gravitational.WallChart
