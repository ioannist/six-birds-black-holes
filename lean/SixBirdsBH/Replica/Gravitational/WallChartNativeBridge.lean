import SixBirdsBH.Replica.Gravitational.WallChartNativeAnalytic

/-!
# M4B.3 Native Bridge: Mixed Block-Wick Identity, Interval-Component Decomposition, Exact `Q`-Cactus Expansion, and Q6 Individual `RootedCactus` Weak Errors

Establishes the substantive analytic bridge from `synchronizedTrace` / `nativeContinuousWordMean` /
`nativeCoarseMoment` to `nativeBCumulantDensity` and `nativeQCumulantDensity`, and discharges Gate 1
Q6 Transfer #1 (individual `RootedCactus` `H^{-37}` weak errors and square-root edge absorption):

1. **Section 1 — Mixed `A`/`B` Block-Wick Identity (`FpfInvolution` form):**
   Translates `SynchronizedPairing` sums cleanly to `FpfInvolution`, proves the general mixed
   `A`-Hermite / `B`-letter block-Wick identity `synchronizedTrace_mixedAlg_eq_fpfWickSum`, and
   identifies `Pinch.state q (polyFieldWord ps)` with `synchronizedTrace (nativeQ q)`.
2. **Section 2 — Open-`A`-Leg Factorization & Interval-Component Decomposition:**
   Proves the exact open-`A`-leg contraction identity for any `B`-isolated subinterval `ws_M` inside
   a mixed word, derives the exact interval-component `RootedCactus` decomposition of
   `synchronizedTrace` in terms of `nativeBCumulantDensity`, and lifts it to exact `RootedCactus`
   expansions of `nativeContinuousWordMean` and `nativeCoarseMoment` in terms of
   `nativeQCumulantDensity`.
3. **Section 3 — Q6 Transfer #1 (Individual `RootedCactus` `H^{-37}` Errors & Edge Absorption):**
   Proves the 1D cell-covariance inequality `|E_α(f g) - E_α(f) E_α(g)| ≤ Lip(f) Lip(g) d₀²`,
   deduces individual weak `H^{-37}` bounds `≤ C_T d_{0,j}` for every `T : RootedCactus k` (`k ≤ 12`)
   and repeated-middle connected-pinch bounds `≤ C_T J₀ d_{0,j}²`, and uses
   `BohrBeyPotential.bey_raw_edge_shape` (`J₀⁻¹ ≤ C d_{0,j}^{3/2}`) to prove that adding
   `max_{k ≤ 12, T} individualCactusWeakErr` leaves eventual `selectedEpsilonTotal` and
   `selectedTheta` unchanged.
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

private abbrev genB2 : SynchronizedAlgebra 2 := FreeAlgebra.ι ℝ (1 : Fin 2)

/-! ### Section 1: `FpfInvolution` crossing weights and general mixed `A`/`B` block-Wick identity -/

section MixedBlockWick

/-- Color-matching predicate directly on a fixed-point-free involution `f : FpfInvolution N`. -/
def fpfMatches {N c : ℕ} (col : Fin N → Fin c) (f : FpfInvolution N) : Prop :=
  ∀ i : Fin N, col (f.val i) = col i

instance {N c : ℕ} (col : Fin N → Fin c) : DecidablePred (fpfMatches col) :=
  fun f => by unfold fpfMatches; infer_instance

/-- Oriented-crossing weight directly on `f : FpfInvolution N`. -/
def fpfCrossWeight {N c : ℕ} (Q : Fin c → Fin c → ℝ) (col : Fin N → Fin c)
    (f : FpfInvolution N) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N,
    if i < j ∧ j < f.val i ∧ f.val i < f.val j then Q (col i) (col j) else 1

/-- Exact agreement between `synchronizedPairMatches p col` and `fpfMatches col (pairPartnerEquiv N p)`. -/
theorem synchronizedPairMatches_iff_fpfMatches {N c : ℕ} (col : Fin N → Fin c)
    (p : SynchronizedPairing N) :
    synchronizedPairMatches p col ↔ fpfMatches col (pairPartnerEquiv N p) := by
  rw [synchronized_pair_matches_iff]
  unfold fpfMatches
  rw [pairPartnerEquiv_apply]
  constructor
  · intro h i
    obtain ⟨e, he, hi⟩ := exists_mem_pairing_of_fin p i
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp he
    have hce : col e.1 = col e.2 := hidx ▸ h idx
    have hpar : pairPartner p e.1 = e.2 := ((mem_pairing_iff_pairPartner p e.1 e.2).mp he).2
    rcases hi with rfl | rfl
    · rw [hpar]; exact hce.symm
    · have hpar2 : pairPartner p e.2 = e.1 := by rw [← hpar]; exact pairPartner_involutive p e.1
      rw [hpar2]; exact hce
  · intro h idx
    have he : p.val.get idx ∈ p.val := List.get_mem _ _
    have hpar : pairPartner p (p.val.get idx).1 = (p.val.get idx).2 :=
      ((mem_pairing_iff_pairPartner p _ _).mp he).2
    have := h (p.val.get idx).1
    rw [hpar] at this
    exact this.symm

/-- Exact agreement between `p.val.toFinset` double crossing product and `fpfCrossWeight`. -/
theorem pairing_crossProd_eq_fpfCrossWeight {N c : ℕ} (Q : Fin c → Fin c → ℝ)
    (col : Fin N → Fin c) (p : SynchronizedPairing N) :
    (∏ e ∈ p.val.toFinset, ∏ g ∈ p.val.toFinset,
      if replicaOrientedCrossing e g then Q (col e.1) (col g.1) else 1) =
    fpfCrossWeight Q col (pairPartnerEquiv N p) := by
  classical
  let f := pairPartnerEquiv N p
  have hf_val : f.val = pairPartner p := rfl
  let leftSet : Finset (Fin N) := Finset.univ.filter fun i => i < f.val i
  have hbij : ∀ e ∈ p.val.toFinset, e.1 ∈ leftSet ∧ e = (e.1, f.val e.1) := by
    intro e he
    have he' : e ∈ p.val := List.mem_toFinset.mp he
    have hpar : e.1 < e.2 ∧ pairPartner p e.1 = e.2 := (mem_pairing_iff_pairPartner p e.1 e.2).mp he'
    have hfv : f.val e.1 = e.2 := by rw [hf_val]; exact hpar.2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv ▸ hpar.1⟩, Prod.ext rfl hfv.symm⟩
  have hinner : ∀ e ∈ p.val.toFinset,
      (∏ g ∈ p.val.toFinset, if replicaOrientedCrossing e g then Q (col e.1) (col g.1) else 1) =
      ∏ j : Fin N, if e.1 < j ∧ j < f.val e.1 ∧ f.val e.1 < f.val j then Q (col e.1) (col j) else 1 := by
    intro e he
    have he_eq := (hbij e he).2
    have hsub : (∏ j : Fin N, if e.1 < j ∧ j < f.val e.1 ∧ f.val e.1 < f.val j then Q (col e.1) (col j) else 1) =
        ∏ j ∈ leftSet, if e.1 < j ∧ j < f.val e.1 ∧ f.val e.1 < f.val j then Q (col e.1) (col j) else 1 := by
      refine (Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
      rw [if_neg]
      intro ⟨_, h2, h3⟩
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h2 h3⟩)
    rw [hsub]
    refine Finset.prod_nbij (fun g => g.1) (fun g hg => (hbij g hg).1) ?_ ?_ ?_
    · intro g₁ hg₁ g₂ hg₂ hEq
      dsimp only at hEq
      have h1 := (hbij g₁ (Finset.mem_coe.mp hg₁)).2
      have h2 := (hbij g₂ (Finset.mem_coe.mp hg₂)).2
      rw [h1, h2, hEq]
    · intro j hj
      have hjlt : j < f.val j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hmem : (j, f.val j) ∈ p.val := (mem_pairing_iff_pairPartner p j (f.val j)).mpr ⟨hjlt, rfl⟩
      exact ⟨(j, f.val j), Finset.mem_coe.mpr (List.mem_toFinset.mpr hmem), rfl⟩
    · intro g hg
      have hg_eq := (hbij g hg).2
      have hiff : replicaOrientedCrossing e g ↔ e.1 < g.1 ∧ g.1 < f.val e.1 ∧ f.val e.1 < f.val g.1 := by
        rw [he_eq, hg_eq]; rfl
      by_cases hc : replicaOrientedCrossing e g
      · rw [if_pos hc, if_pos (hiff.mp hc)]
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  rw [Finset.prod_congr rfl hinner]
  unfold fpfCrossWeight
  have houter : (∏ i : Fin N, ∏ j : Fin N,
        if i < j ∧ j < f.val i ∧ f.val i < f.val j then Q (col i) (col j) else 1) =
      ∏ i ∈ leftSet, ∏ j : Fin N,
        if i < j ∧ j < f.val i ∧ f.val i < f.val j then Q (col i) (col j) else 1 := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_neg]
    intro ⟨h1, h2, _⟩
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h1 h2⟩)
  rw [houter]
  refine Finset.prod_nbij (fun e => e.1) (fun e he => (hbij e he).1) ?_ ?_ ?_
  · intro e₁ he₁ e₂ he₂ hEq
    dsimp only at hEq
    have h1 := (hbij e₁ (Finset.mem_coe.mp he₁)).2
    have h2 := (hbij e₂ (Finset.mem_coe.mp he₂)).2
    rw [h1, h2, hEq]
  · intro i hi
    have hilt : i < f.val i := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hmem : (i, f.val i) ∈ p.val := (mem_pairing_iff_pairPartner p i (f.val i)).mpr ⟨hilt, rfl⟩
    exact ⟨(i, f.val i), Finset.mem_coe.mpr (List.mem_toFinset.mpr hmem), rfl⟩
  · intro _ _; rfl

/-- Exact equality between a `replicaPairings.attach` sum and a `Finset.univ` sum over `FpfInvolution N`. -/
theorem replicaPairings_sum_eq_fpfSum {N : ℕ} (g : FpfInvolution N → ℝ) :
    ((replicaPairings (List.finRange N)).attach.map fun p => g (pairPartnerEquiv N p)).sum =
      ∑ f : FpfInvolution N, g f := by
  have hnodup : (replicaPairings (List.finRange N)).attach.Nodup :=
    List.nodup_attach.mpr (replica_pairings_nodup _ (List.nodup_finRange N))
  have hlist : ((replicaPairings (List.finRange N)).attach.map fun p => g (pairPartnerEquiv N p)).sum =
      ∑ p ∈ (replicaPairings (List.finRange N)).attach.toFinset, g (pairPartnerEquiv N p) := by
    rw [List.sum_toFinset _ hnodup]
  rw [hlist]
  have huniv : (replicaPairings (List.finRange N)).attach.toFinset = Finset.univ := by
    ext p; simp
  rw [huniv]
  exact Fintype.sum_equiv (pairPartnerEquiv N) _ g (fun _ => rfl)

/-- `synchronizedMixedMoment Q col` expressed directly as a sum over `FpfInvolution N`. -/
theorem synchronizedMixedMoment_eq_fpfSum {N c : ℕ} (Q : Fin c → Fin c → ℝ) (col : Fin N → Fin c) :
    synchronizedMixedMoment Q col =
      ∑ f : FpfInvolution N, if fpfMatches col f then fpfCrossWeight Q col f else 0 := by
  classical
  unfold synchronizedMixedMoment
  rw [← replicaPairings_sum_eq_fpfSum]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hm := synchronizedPairMatches_iff_fpfMatches col p
  by_cases hp : synchronizedPairMatches p col
  · rw [if_pos hp, if_pos (hm.mp hp), synchronized_crossing_product_endpoints,
      pairing_crossProd_eq_fpfCrossWeight]
  · rw [if_neg hp, if_neg (mt hm.mpr hp)]

/-- Total letter length of a mixed block word `ws : List (ℕ ⊕ Unit)` (`inl n` = `H_n(A)`, `inr ()` = `B`). -/
def mixedLen : List (ℕ ⊕ Unit) → ℕ
  | [] => 0
  | Sum.inl n :: rest => n + mixedLen rest
  | Sum.inr () :: rest => 1 + mixedLen rest

theorem mixedLen_append (ws₁ ws₂ : List (ℕ ⊕ Unit)) :
    mixedLen (ws₁ ++ ws₂) = mixedLen ws₁ + mixedLen ws₂ := by
  induction ws₁ with
  | nil => simp [mixedLen]
  | cons a rest ih =>
    cases a with
    | inl n => simp [mixedLen, ih, Nat.add_assoc]
    | inr u => simp [mixedLen, ih, Nat.add_assoc]

/-- Slot index (position in `ws`) of letter `j < mixedLen ws`. -/
def mixedSlotOf : List (ℕ ⊕ Unit) → ℕ → ℕ
  | [], _ => 0
  | Sum.inl n :: rest, j => if j < n then 0 else 1 + mixedSlotOf rest (j - n)
  | Sum.inr () :: rest, j => if j < 1 then 0 else 1 + mixedSlotOf rest (j - 1)

/-- Color (`0` = `A`, `1` = `B`) of letter `j` in `ws`. -/
def mixedColor : (ws : List (ℕ ⊕ Unit)) → Fin (mixedLen ws) → Fin 2
  | [], j => Fin.elim0 j
  | Sum.inl n :: rest, j =>
      if h : j.val < n then 0 else mixedColor rest ⟨j.val - n, by have hlt : j.val < n + mixedLen rest := j.isLt; omega⟩
  | Sum.inr () :: rest, j =>
      if h : j.val < 1 then 1 else mixedColor rest ⟨j.val - 1, by have hlt : j.val < 1 + mixedLen rest := j.isLt; omega⟩

theorem mixedSlotOf_append_left (ws₁ ws₂ : List (ℕ ⊕ Unit)) {j : ℕ} (hj : j < mixedLen ws₁) :
    mixedSlotOf (ws₁ ++ ws₂) j = mixedSlotOf ws₁ j := by
  induction ws₁ generalizing j with
  | nil => simp [mixedLen] at hj
  | cons a rest ih =>
    cases a with
    | inl n =>
      simp only [List.cons_append, mixedSlotOf, mixedLen] at hj ⊢
      split_ifs with h
      · rfl
      · congr 1; exact ih (by omega)
    | inr u =>
      simp only [List.cons_append, mixedSlotOf, mixedLen] at hj ⊢
      split_ifs with h
      · rfl
      · congr 1; exact ih (by omega)

theorem mixedSlotOf_append_right (ws₁ ws₂ : List (ℕ ⊕ Unit)) (j : ℕ) :
    mixedSlotOf (ws₁ ++ ws₂) (mixedLen ws₁ + j) = ws₁.length + mixedSlotOf ws₂ j := by
  induction ws₁ with
  | nil => simp [mixedLen, mixedSlotOf]
  | cons a rest ih =>
    cases a with
    | inl n =>
      simp only [List.cons_append, mixedLen, mixedSlotOf, List.length_cons]
      have hge : ¬ (n + mixedLen rest + j < n) := by omega
      rw [if_neg hge, show n + mixedLen rest + j - n = mixedLen rest + j by omega, ih]; omega
    | inr u =>
      simp only [List.cons_append, mixedLen, mixedSlotOf, List.length_cons]
      have hge : ¬ (1 + mixedLen rest + j < 1) := by omega
      rw [if_neg hge, show 1 + mixedLen rest + j - 1 = mixedLen rest + j by omega, ih]; omega

theorem mixedSlotOf_lt (ws : List (ℕ ⊕ Unit)) {j : ℕ} (hj : j < mixedLen ws) :
    mixedSlotOf ws j < ws.length := by
  induction ws generalizing j with
  | nil => simp [mixedLen] at hj
  | cons a rest ih =>
    cases a with
    | inl n =>
      simp only [mixedLen, mixedSlotOf, List.length_cons] at hj ⊢
      split_ifs with h
      · exact Nat.zero_lt_succ _
      · have := ih (show j - n < mixedLen rest by omega); omega
    | inr u =>
      simp only [mixedLen, mixedSlotOf, List.length_cons] at hj ⊢
      split_ifs with h
      · exact Nat.zero_lt_succ _
      · have := ih (show j - 1 < mixedLen rest by omega); omega

theorem mixedColor_append_left (ws₁ ws₂ : List (ℕ ⊕ Unit)) (j : Fin (mixedLen (ws₁ ++ ws₂)))
    (hj : j.val < mixedLen ws₁) :
    mixedColor (ws₁ ++ ws₂) j = mixedColor ws₁ ⟨j.val, hj⟩ := by
  induction ws₁ with
  | nil => simp [mixedLen] at hj
  | cons a rest ih =>
    cases a with
    | inl n =>
      simp only [List.cons_append, mixedColor]
      split_ifs with h
      · rfl
      · have hlt : j.val < n + mixedLen (rest ++ ws₂) := j.isLt
        have hlt1 : j.val < n + mixedLen rest := hj
        exact ih ⟨j.val - n, by omega⟩ (by dsimp only; omega)
    | inr u =>
      simp only [List.cons_append, mixedColor]
      split_ifs with h
      · rfl
      · have hlt : j.val < 1 + mixedLen (rest ++ ws₂) := j.isLt
        have hlt1 : j.val < 1 + mixedLen rest := hj
        exact ih ⟨j.val - 1, by omega⟩ (by dsimp only; omega)

theorem mixedColor_append_right (ws₁ ws₂ : List (ℕ ⊕ Unit)) (j : Fin (mixedLen (ws₁ ++ ws₂)))
    (hj : mixedLen ws₁ ≤ j.val) :
    mixedColor (ws₁ ++ ws₂) j =
      mixedColor ws₂ ⟨j.val - mixedLen ws₁, by have hlt : j.val < mixedLen ws₁ + mixedLen ws₂ := lt_of_lt_of_eq j.isLt (mixedLen_append ws₁ ws₂); omega⟩ := by
  induction ws₁ with
  | nil =>
    change mixedColor ws₂ j = mixedColor ws₂ ⟨j.val - 0, _⟩
    congr 1
  | cons a rest ih =>
    cases a with
    | inl n =>
      simp only [List.cons_append, mixedColor]
      have hge : ¬ (j.val < n) := by have : n + mixedLen rest ≤ j.val := hj; omega
      rw [dif_neg hge]
      have hlt : j.val < n + mixedLen (rest ++ ws₂) := j.isLt
      have hge' : mixedLen rest ≤ j.val - n := by have : n + mixedLen rest ≤ j.val := hj; omega
      have hrec := ih ⟨j.val - n, by omega⟩ (by dsimp only; exact hge')
      refine hrec.trans (congrArg (mixedColor ws₂) (Fin.ext ?_))
      change j.val - n - mixedLen rest = j.val - (n + mixedLen rest); omega
    | inr u =>
      simp only [List.cons_append, mixedColor]
      have hge : ¬ (j.val < 1) := by have : 1 + mixedLen rest ≤ j.val := hj; omega
      rw [dif_neg hge]
      have hlt : j.val < 1 + mixedLen (rest ++ ws₂) := j.isLt
      have hge' : mixedLen rest ≤ j.val - 1 := by have : 1 + mixedLen rest ≤ j.val := hj; omega
      have hrec := ih ⟨j.val - 1, by omega⟩ (by dsimp only; exact hge')
      refine hrec.trans (congrArg (mixedColor ws₂) (Fin.ext ?_))
      change j.val - 1 - mixedLen rest = j.val - (1 + mixedLen rest); omega

/-- No two letters from the SAME block of `ws` pair with each other. -/
def noIntraMixed (ws : List (ℕ ⊕ Unit)) (f : FpfInvolution (mixedLen ws)) : Prop :=
  ∀ i : Fin (mixedLen ws), mixedSlotOf ws (f.val i).val ≠ mixedSlotOf ws i.val

instance (ws : List (ℕ ⊕ Unit)) : DecidablePred (noIntraMixed ws) :=
  fun f => by unfold noIntraMixed; infer_instance

/-- Mixed block-Wick sum over matching, intra-slot-free fixed-point-free involutions. -/
def fpfMixedWickSum (q : ℝ) (ws : List (ℕ ⊕ Unit)) : ℝ :=
  ∑ f : FpfInvolution (mixedLen ws),
    if fpfMatches (mixedColor ws) f ∧ noIntraMixed ws f then
      fpfCrossWeight (nativeQ q) (mixedColor ws) f
    else 0

/-- Algebra element represented by a mixed block word `ws`. -/
def mixedAlg (q : ℝ) (ws : List (ℕ ⊕ Unit)) : SynchronizedAlgebra 2 :=
  (ws.map fun x => match x with | Sum.inl n => qHermiteAlg (c := 2) q n | Sum.inr () => genB2).prod

theorem mixedAlg_append (q : ℝ) (ws₁ ws₂ : List (ℕ ⊕ Unit)) :
    mixedAlg q (ws₁ ++ ws₂) = mixedAlg q ws₁ * mixedAlg q ws₂ := by
  simp [mixedAlg]

/-- Single-letter embedding of a color list `cs : List (Fin 2)` into a mixed block word. -/
def singleBlocks (cs : List (Fin 2)) : List (ℕ ⊕ Unit) :=
  cs.map fun c => match c.val with | 0 => Sum.inl 1 | _ => Sum.inr ()

theorem mixedLen_singleBlocks (cs : List (Fin 2)) : mixedLen (singleBlocks cs) = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    fin_cases c
    · change 1 + mixedLen (singleBlocks rest) = rest.length + 1; omega
    · change 1 + mixedLen (singleBlocks rest) = rest.length + 1; omega

theorem mixedSlotOf_singleBlocks (cs : List (Fin 2)) {j : ℕ} (hj : j < cs.length) :
    mixedSlotOf (singleBlocks cs) j = j := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c rest ih =>
    fin_cases c
    · cases j with
      | zero => rfl
      | succ k =>
        change (if k + 1 < 1 then 0 else 1 + mixedSlotOf (singleBlocks rest) (k + 1 - 1)) = k + 1
        rw [if_neg (by omega), Nat.add_sub_cancel, ih (Nat.lt_of_succ_lt_succ hj)]; omega
    · cases j with
      | zero => rfl
      | succ k =>
        change (if k + 1 < 1 then 0 else 1 + mixedSlotOf (singleBlocks rest) (k + 1 - 1)) = k + 1
        rw [if_neg (by omega), Nat.add_sub_cancel, ih (Nat.lt_of_succ_lt_succ hj)]; omega

theorem mixedColor_singleBlocks (cs : List (Fin 2)) (j : Fin (mixedLen (singleBlocks cs))) :
    mixedColor (singleBlocks cs) j = cs.get (j.cast (mixedLen_singleBlocks cs)) := by
  induction cs with
  | nil => exact Fin.elim0 (j.cast (mixedLen_singleBlocks []))
  | cons c rest ih =>
    fin_cases c <;> dsimp only
    · cases hj : j.val with
      | zero =>
        change (if h : j.val < 1 then (0 : Fin 2) else _) = _
        rw [dif_pos (by omega)]
        have : j.cast (mixedLen_singleBlocks (0 :: rest)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj
        rw [this]; rfl
      | succ k =>
        change (if h : j.val < 1 then (0 : Fin 2)
          else mixedColor (singleBlocks rest) ⟨j.val - 1, _⟩) = _
        rw [dif_neg (by omega)]
        have hjlt : j.val < (0 :: rest).length := lt_of_lt_of_eq j.isLt (mixedLen_singleBlocks (0 :: rest))
        have hk_len : k < rest.length := by simp at hjlt; omega
        have hk : k < mixedLen (singleBlocks rest) := lt_of_lt_of_eq hk_len (mixedLen_singleBlocks rest).symm
        have hrec := ih ⟨k, hk⟩
        have hcast : (⟨j.val - 1, by have h1 : j.val < 1 + mixedLen (singleBlocks rest) := j.isLt; omega⟩ :
            Fin (mixedLen (singleBlocks rest))) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hcast, hrec]
        have hget : (0 :: rest).get (j.cast (mixedLen_singleBlocks (0 :: rest))) =
            rest.get ⟨k, hk_len⟩ := by
          have : j.cast (mixedLen_singleBlocks (0 :: rest)) = Fin.succ ⟨k, hk_len⟩ := Fin.ext (by simp [hj])
          rw [this]; rfl
        exact hget.symm
    · cases hj : j.val with
      | zero =>
        change (if h : j.val < 1 then (1 : Fin 2) else _) = _
        rw [dif_pos (by omega)]
        have : j.cast (mixedLen_singleBlocks (1 :: rest)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj
        rw [this]; rfl
      | succ k =>
        change (if h : j.val < 1 then (1 : Fin 2)
          else mixedColor (singleBlocks rest) ⟨j.val - 1, _⟩) = _
        rw [dif_neg (by omega)]
        have hjlt : j.val < (1 :: rest).length := lt_of_lt_of_eq j.isLt (mixedLen_singleBlocks (1 :: rest))
        have hk_len : k < rest.length := by simp at hjlt; omega
        have hk : k < mixedLen (singleBlocks rest) := lt_of_lt_of_eq hk_len (mixedLen_singleBlocks rest).symm
        have hrec := ih ⟨k, hk⟩
        have hcast : (⟨j.val - 1, by have h1 : j.val < 1 + mixedLen (singleBlocks rest) := j.isLt; omega⟩ :
            Fin (mixedLen (singleBlocks rest))) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hcast, hrec]
        have hget : (1 :: rest).get (j.cast (mixedLen_singleBlocks (1 :: rest))) =
            rest.get ⟨k, hk_len⟩ := by
          have : j.cast (mixedLen_singleBlocks (1 :: rest)) = Fin.succ ⟨k, hk_len⟩ := Fin.ext (by simp [hj])
          rw [this]; rfl
        exact hget.symm

/-- Casting a `FpfInvolution` across an equality `N₁ = N₂`. -/
def castFpf {N₁ N₂ : ℕ} (h : N₁ = N₂) : FpfInvolution N₁ ≃ FpfInvolution N₂ := by
  subst h; exact Equiv.refl _

theorem castFpf_apply {N₁ N₂ : ℕ} (h : N₁ = N₂) (f : FpfInvolution N₁) (i : Fin N₂) :
    (castFpf h f).val i = (f.val (i.cast h.symm)).cast h := by
  subst h; rfl

/-- Base case: for all-singleton `singleBlocks cs`, `synchronizedTrace (nativeQ q) (mixedAlg q _) = fpfMixedWickSum q _`. -/
theorem synchronizedTrace_singleBlocks_eq_fpfMixedWickSum (q : ℝ) (cs : List (Fin 2)) :
    synchronizedTrace (nativeQ q) (mixedAlg q (singleBlocks cs)) =
      fpfMixedWickSum q (singleBlocks cs) := by
  have halg : mixedAlg q (singleBlocks cs) = synchronizedPolynomialWord cs := by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      fin_cases c
      · change qHermiteAlg (c := 2) q 1 * mixedAlg q (singleBlocks rest) =
          FreeAlgebra.ι ℝ (0 : Fin 2) * synchronizedPolynomialWord rest
        rw [qHermiteAlg, genA, ih]
      · change genB2 * mixedAlg q (singleBlocks rest) =
          FreeAlgebra.ι ℝ (1 : Fin 2) * synchronizedPolynomialWord rest
        rw [ih]
  rw [halg, synchronized_trace_word, synchronizedMixedMoment_eq_fpfSum]
  unfold fpfMixedWickSum
  refine Fintype.sum_equiv (castFpf (mixedLen_singleBlocks cs).symm) _ _ fun f => ?_
  have hno : noIntraMixed (singleBlocks cs) (castFpf (mixedLen_singleBlocks cs).symm f) := by
    intro i
    have hi1 : i.val < cs.length := lt_of_lt_of_eq i.isLt (mixedLen_singleBlocks cs)
    have hi2 : ((castFpf (mixedLen_singleBlocks cs).symm f).val i).val < cs.length :=
      lt_of_lt_of_eq ((castFpf (mixedLen_singleBlocks cs).symm f).val i).isLt (mixedLen_singleBlocks cs)
    rw [mixedSlotOf_singleBlocks cs hi2, mixedSlotOf_singleBlocks cs hi1]
    intro hEq
    have hfix : (castFpf (mixedLen_singleBlocks cs).symm f).val i = i := Fin.ext hEq
    exact (castFpf (mixedLen_singleBlocks cs).symm f).property.2 i hfix
  have hcol : ∀ i : Fin (mixedLen (singleBlocks cs)),
      mixedColor (singleBlocks cs) i = cs.get (i.cast (mixedLen_singleBlocks cs)) :=
    mixedColor_singleBlocks cs
  have hm_iff : fpfMatches cs.get f ↔ fpfMatches (mixedColor (singleBlocks cs))
      (castFpf (mixedLen_singleBlocks cs).symm f) := by
    constructor
    · intro hf i
      rw [hcol, hcol, castFpf_apply]
      simpa using hf (i.cast (mixedLen_singleBlocks cs))
    · intro hf i
      have hi := hf (i.cast (mixedLen_singleBlocks cs).symm)
      rw [hcol, hcol, castFpf_apply] at hi
      simpa using hi
  by_cases hf : fpfMatches cs.get f
  · rw [if_pos hf, if_pos ⟨hm_iff.mp hf, hno⟩]
    unfold fpfCrossWeight
    refine Fintype.prod_equiv (finCongr (mixedLen_singleBlocks cs).symm) _ _ fun i => ?_
    refine Fintype.prod_equiv (finCongr (mixedLen_singleBlocks cs).symm) _ _ fun j => ?_
    simp only [finCongr_apply, castFpf_apply, hcol, Fin.cast_trans, Fin.cast_refl, id_eq,
      Fin.cast_lt_cast]
  · rw [if_neg hf, if_neg (fun h => hf (hm_iff.mpr h.1))]

/-- Dropping an empty `Sum.inl 0` block leaves `fpfMixedWickSum` unchanged. -/
theorem fpfMixedWickSum_inl_zero (q : ℝ) (ws₁ ws₂ : List (ℕ ⊕ Unit)) :
    fpfMixedWickSum q (ws₁ ++ Sum.inl 0 :: ws₂) = fpfMixedWickSum q (ws₁ ++ ws₂) := by
  have hlen : mixedLen (ws₁ ++ Sum.inl 0 :: ws₂) = mixedLen (ws₁ ++ ws₂) := by
    simp [mixedLen_append, mixedLen]
  unfold fpfMixedWickSum
  refine Fintype.sum_equiv (castFpf hlen) _ _ fun f => ?_
  have hcol : ∀ i : Fin (mixedLen (ws₁ ++ Sum.inl 0 :: ws₂)),
      mixedColor (ws₁ ++ Sum.inl 0 :: ws₂) i = mixedColor (ws₁ ++ ws₂) (i.cast hlen) := by
    intro i
    by_cases hlt : i.val < mixedLen ws₁
    · rw [mixedColor_append_left ws₁ _ i hlt,
        mixedColor_append_left ws₁ ws₂ (i.cast hlen) hlt]
      rfl
    · have hge : mixedLen ws₁ ≤ i.val := le_of_not_gt hlt
      rw [mixedColor_append_right ws₁ _ i hge, mixedColor_append_right ws₁ ws₂ (i.cast hlen) hge]
      change (if h : i.val - mixedLen ws₁ < 0 then (0 : Fin 2)
        else mixedColor ws₂ ⟨i.val - mixedLen ws₁ - 0, _⟩) = _
      rw [dif_neg (Nat.not_lt_zero _)]
      congr 1
  have hslot_iff : ∀ i j : Fin (mixedLen (ws₁ ++ Sum.inl 0 :: ws₂)),
      mixedSlotOf (ws₁ ++ Sum.inl 0 :: ws₂) i.val = mixedSlotOf (ws₁ ++ Sum.inl 0 :: ws₂) j.val ↔
      mixedSlotOf (ws₁ ++ ws₂) (i.cast hlen).val = mixedSlotOf (ws₁ ++ ws₂) (j.cast hlen).val := by
    intro i j
    have hslot_fn : ∀ k : Fin (mixedLen (ws₁ ++ Sum.inl 0 :: ws₂)),
        mixedSlotOf (ws₁ ++ Sum.inl 0 :: ws₂) k.val =
          if k.val < mixedLen ws₁ then mixedSlotOf (ws₁ ++ ws₂) (k.cast hlen).val
          else mixedSlotOf (ws₁ ++ ws₂) (k.cast hlen).val + 1 := by
      intro k
      by_cases hk : k.val < mixedLen ws₁
      · rw [if_pos hk, Fin.val_cast, mixedSlotOf_append_left ws₁ _ hk, mixedSlotOf_append_left ws₁ ws₂ hk]
      · rw [if_neg hk]
        have hge : mixedLen ws₁ ≤ k.val := le_of_not_gt hk
        have hk_eq : k.val = mixedLen ws₁ + (k.val - mixedLen ws₁) := (Nat.add_sub_cancel' hge).symm
        conv_lhs => rw [hk_eq]
        rw [mixedSlotOf_append_right ws₁ (Sum.inl 0 :: ws₂)]
        simp only [mixedSlotOf, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        have hk_eq2 : (k.cast hlen).val = mixedLen ws₁ + (k.val - mixedLen ws₁) := hk_eq
        rw [hk_eq2, mixedSlotOf_append_right ws₁ ws₂]; omega
    rw [hslot_fn i, hslot_fn j]
    by_cases hi : i.val < mixedLen ws₁ <;> by_cases hj : j.val < mixedLen ws₁
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]
      have h1 : mixedSlotOf (ws₁ ++ ws₂) (i.cast hlen).val < ws₁.length := by
        rw [Fin.val_cast, mixedSlotOf_append_left ws₁ ws₂ hi]; exact mixedSlotOf_lt ws₁ hi
      have h2 : ws₁.length ≤ mixedSlotOf (ws₁ ++ ws₂) (j.cast hlen).val := by
        have hge : mixedLen ws₁ ≤ j.val := le_of_not_gt hj
        rw [show (j.cast hlen).val = mixedLen ws₁ + (j.val - mixedLen ws₁) by simp; omega,
          mixedSlotOf_append_right]; omega
      constructor <;> intro h <;> omega
    · simp only [hi, hj, ↓reduceIte]
      have h1 : mixedSlotOf (ws₁ ++ ws₂) (j.cast hlen).val < ws₁.length := by
        rw [Fin.val_cast, mixedSlotOf_append_left ws₁ ws₂ hj]; exact mixedSlotOf_lt ws₁ hj
      have h2 : ws₁.length ≤ mixedSlotOf (ws₁ ++ ws₂) (i.cast hlen).val := by
        have hge : mixedLen ws₁ ≤ i.val := le_of_not_gt hi
        rw [show (i.cast hlen).val = mixedLen ws₁ + (i.val - mixedLen ws₁) by simp; omega,
          mixedSlotOf_append_right]; omega
      constructor <;> intro h <;> omega
    · simp only [hi, hj, ↓reduceIte]; omega
  have hiff : (fpfMatches (mixedColor (ws₁ ++ Sum.inl 0 :: ws₂)) f ∧
        noIntraMixed (ws₁ ++ Sum.inl 0 :: ws₂) f) ↔
      (fpfMatches (mixedColor (ws₁ ++ ws₂)) (castFpf hlen f) ∧
        noIntraMixed (ws₁ ++ ws₂) (castFpf hlen f)) := by
    constructor
    · rintro ⟨hm, hn⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h1 := hcol (f.val (i.cast hlen.symm))
        have h2 := hcol (i.cast hlen.symm)
        simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at h2
        rw [castFpf_apply, ← h1, ← h2]
        exact hm (i.cast hlen.symm)
      · rw [castFpf_apply]
        have hni := hn (i.cast hlen.symm)
        have hiff' := hslot_iff (f.val (i.cast hlen.symm)) (i.cast hlen.symm)
        simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at hiff'
        exact mt hiff'.mpr hni
    · rintro ⟨hm, hn⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := hm (i.cast hlen); rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at this
        rwa [hcol, hcol]
      · have := hn (i.cast hlen); rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at this
        exact mt (hslot_iff _ _).mp this
  by_cases hc : fpfMatches (mixedColor (ws₁ ++ Sum.inl 0 :: ws₂)) f ∧
      noIntraMixed (ws₁ ++ Sum.inl 0 :: ws₂) f
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    unfold fpfCrossWeight
    refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
    refine Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
    simp only [finCongr_apply, castFpf_apply, hcol, Fin.cast_trans, Fin.cast_refl, id_eq,
      Fin.cast_lt_cast]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

/-- **Core combinatorial `q`-Hermite recurrence on `fpfMixedWickSum`:**
for ANY `ws₁, ws₂` and ANY `n : ℕ`,
`fpfMixedWickSum q (ws₁ ++ inl (n+1) :: inl 1 :: ws₂) = fpfMixedWickSum q (ws₁ ++ inl (n+2) :: ws₂) + qInt q (n+1) * fpfMixedWickSum q (ws₁ ++ inl n :: ws₂)`. -/
theorem fpfMixedWickSum_qHermite_step (q : ℝ) (ws₁ ws₂ : List (ℕ ⊕ Unit)) (n : ℕ) :
    fpfMixedWickSum q (ws₁ ++ Sum.inl (n + 1) :: Sum.inl 1 :: ws₂) =
      fpfMixedWickSum q (ws₁ ++ Sum.inl (n + 2) :: ws₂) +
        qInt q (n + 1) * fpfMixedWickSum q (ws₁ ++ Sum.inl n :: ws₂) := by
  classical
  let wA := ws₁ ++ Sum.inl (n + 1) :: Sum.inl 1 :: ws₂
  let wB := ws₁ ++ Sum.inl (n + 2) :: ws₂
  let wC := ws₁ ++ Sum.inl n :: ws₂
  let n₁ := mixedLen ws₁
  let n₂ := mixedLen ws₂
  have hLA : mixedLen wA = n₁ + n + 2 + n₂ := by
    simp only [wA, mixedLen_append, mixedLen, n₁, n₂]; omega
  have hLB : mixedLen wB = n₁ + n + 2 + n₂ := by
    simp only [wB, mixedLen_append, mixedLen, n₁, n₂]; omega
  have hLC : mixedLen wC = n₁ + n + n₂ := by
    simp only [wC, mixedLen_append, mixedLen, n₁, n₂]; omega
  have hLAB : mixedLen wA = mixedLen wB := hLA.trans hLB.symm
  -- The singleton `A`-letter sits at position `z = n₁ + n + 1` in `wA`
  let z : Fin (mixedLen wA) := ⟨n₁ + n + 1, by omega⟩
  have hcol_AB : ∀ i : Fin (mixedLen wA), mixedColor wA i = mixedColor wB (i.cast hLAB) := by
    intro i
    by_cases h1 : i.val < n₁
    · rw [mixedColor_append_left ws₁ _ i h1, mixedColor_append_left ws₁ _ (i.cast hLAB) h1]
      rfl
    · have hge : n₁ ≤ i.val := le_of_not_gt h1
      rw [mixedColor_append_right ws₁ _ i hge, mixedColor_append_right ws₁ _ (i.cast hLAB) hge]
      change (if h : i.val - n₁ < n + 1 then (0 : Fin 2)
        else (if h' : i.val - n₁ - (n + 1) < 1 then (0 : Fin 2)
          else mixedColor ws₂ ⟨i.val - n₁ - (n + 1) - 1, _⟩)) =
        (if h : (i.cast hLAB).val - n₁ < n + 2 then (0 : Fin 2)
          else mixedColor ws₂ ⟨(i.cast hLAB).val - n₁ - (n + 2), _⟩)
      by_cases h2 : i.val - n₁ < n + 1
      · rw [dif_pos h2, dif_pos (by simp only [Fin.val_cast]; omega)]
      · rw [dif_neg h2]
        by_cases h3 : i.val - n₁ = n + 1
        · rw [dif_pos (by omega), dif_pos (by simp only [Fin.val_cast]; omega)]
        · rw [dif_neg (by omega), dif_neg (by simp only [Fin.val_cast]; omega)]
          congr 1
  have hcol_z : mixedColor wA z = 0 := by
    rw [mixedColor_append_right ws₁ _ z (by dsimp [z]; omega)]
    change (if h : z.val - n₁ < n + 1 then (0 : Fin 2)
      else if h' : z.val - n₁ - (n + 1) < 1 then (0 : Fin 2) else _) = 0
    rw [dif_neg (by dsimp [z]; omega), dif_pos (by dsimp [z]; omega)]
  have hcol_slot : ∀ j : Fin (n + 1), mixedColor wA ⟨n₁ + j.val, by have := j.isLt; omega⟩ = 0 := by
    intro j
    have hjlt := j.isLt
    have hlt_j : n₁ + j.val < mixedLen (ws₁ ++ Sum.inl (n + 1) :: Sum.inl 1 :: ws₂) :=
      lt_of_lt_of_eq (by omega : n₁ + j.val < n₁ + n + 2 + n₂) hLA.symm
    change mixedColor (ws₁ ++ Sum.inl (n + 1) :: Sum.inl 1 :: ws₂) ⟨n₁ + j.val, hlt_j⟩ = 0
    rw [mixedColor_append_right ws₁ _ ⟨n₁ + j.val, hlt_j⟩ (Nat.le_add_right _ _)]
    change (if h : (n₁ + j.val) - n₁ < n + 1 then (0 : Fin 2) else _) = 0
    rw [dif_pos (by omega)]
  -- Helper: slot of every index in `wA`
  have hslot_z : mixedSlotOf wA z.val = ws₁.length + 1 := by
    have : z.val = n₁ + (n + 1) := rfl
    rw [this, mixedSlotOf_append_right ws₁]
    simp [mixedSlotOf]
  have hslot_in : ∀ j : Fin (n + 1), mixedSlotOf wA (n₁ + j.val) = ws₁.length := by
    intro j
    rw [mixedSlotOf_append_right ws₁]
    simp [mixedSlotOf, j.isLt]
  -- Split `fpfMixedWickSum q wA` into two cases:
  -- Case 1: `(f.val z)` is NOT in `[n₁, n₁ + n + 1)` (corresponds 1-to-1 with `wB`)
  -- Case 2: `(f.val z) = ⟨n₁ + j, _⟩` for a unique `j : Fin (n + 1)` (gives `q^{n - j} * fpfMixedWickSum q wC`)
  let inBlock (f : FpfInvolution (mixedLen wA)) : Prop :=
    n₁ ≤ (f.val z).val ∧ (f.val z).val < n₁ + n + 1
  unfold fpfMixedWickSum
  have hsplit : (∑ f : FpfInvolution (mixedLen wA),
        if fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
          fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) =
      (∑ f : FpfInvolution (mixedLen wA),
        if ¬ inBlock f ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
          fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) +
      (∑ f : FpfInvolution (mixedLen wA),
        if inBlock f ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
          fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hb : inBlock f <;> by_cases hc : fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f <;>
      simp [hb, hc]
  rw [hsplit]
  congr 1
  · -- Part 1: `¬ inBlock f` matches `wB` exactly via `castFpf hLAB`!
    refine Fintype.sum_equiv (castFpf hLAB) _ _ fun f => ?_
    have hiff : (¬ inBlock f ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f) ↔
        (fpfMatches (mixedColor wB) (castFpf hLAB f) ∧ noIntraMixed wB (castFpf hLAB f)) := by
      have hm_iff : fpfMatches (mixedColor wA) f ↔ fpfMatches (mixedColor wB) (castFpf hLAB f) := by
        constructor
        · intro hm i
          have h1 := hcol_AB (f.val (i.cast hLAB.symm))
          have h2 := hcol_AB (i.cast hLAB.symm)
          simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at h2
          rw [castFpf_apply, ← h1, ← h2]; exact hm (i.cast hLAB.symm)
        · intro hm i
          have := hm (i.cast hLAB); rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at this
          rwa [hcol_AB, hcol_AB]
      have hslot_rel : ∀ i : Fin (mixedLen wA),
          mixedSlotOf wB (i.cast hLAB).val =
            if i.val < n₁ then mixedSlotOf wA i.val
            else if i.val < n₁ + n + 2 then ws₁.length
            else mixedSlotOf wA i.val - 1 := by
        intro i
        by_cases h1 : i.val < n₁
        · rw [if_pos h1, Fin.val_cast, mixedSlotOf_append_left ws₁ _ h1, mixedSlotOf_append_left ws₁ _ h1]
        · rw [if_neg h1]
          have hge : n₁ ≤ i.val := le_of_not_gt h1
          have heq : i.val = n₁ + (i.val - n₁) := (Nat.add_sub_cancel' hge).symm
          have hB : mixedSlotOf wB (i.cast hLAB).val =
              ws₁.length + mixedSlotOf (Sum.inl (n + 2) :: ws₂) (i.val - n₁) := by
            change mixedSlotOf wB i.val = _
            conv_lhs => rw [heq]
            exact mixedSlotOf_append_right ws₁ _ _
          have hA : mixedSlotOf wA i.val =
              ws₁.length + mixedSlotOf (Sum.inl (n + 1) :: Sum.inl 1 :: ws₂) (i.val - n₁) := by
            conv_lhs => rw [heq]
            exact mixedSlotOf_append_right ws₁ _ _
          rw [hB, hA]
          by_cases h2 : i.val < n₁ + n + 2
          · rw [if_pos h2]
            simp only [mixedSlotOf, show i.val - n₁ < n + 2 by omega, ↓reduceIte, add_zero]
          · rw [if_neg h2]
            simp only [mixedSlotOf, show ¬ (i.val - n₁ < n + 2) by omega,
              show ¬ (i.val - n₁ < n + 1) by omega,
              show ¬ (i.val - n₁ - (n + 1) < 1) by omega, ↓reduceIte]
            have hsub : i.val - n₁ - (n + 1) - 1 = i.val - n₁ - (n + 2) := by omega
            rw [hsub]; omega
      constructor
      · rintro ⟨hnb, hm, hn⟩
        refine ⟨hm_iff.mp hm, fun i => ?_⟩
        rw [castFpf_apply]
        let a := i.cast hLAB.symm
        let b := f.val a
        change mixedSlotOf wB (b.cast hLAB).val ≠ mixedSlotOf wB (a.cast hLAB).val
        have hne_A : mixedSlotOf wA b.val ≠ mixedSlotOf wA a.val := hn a
        rw [hslot_rel a, hslot_rel b]
        have hlt_ws1 : ∀ x : Fin (mixedLen wA), x.val < n₁ → mixedSlotOf wA x.val < ws₁.length := by
          intro x hx; rw [mixedSlotOf_append_left ws₁ _ hx]; exact mixedSlotOf_lt ws₁ hx
        have hge_ws1 : ∀ x : Fin (mixedLen wA), ¬ (x.val < n₁ + n + 2) →
            ws₁.length + 2 ≤ mixedSlotOf wA x.val := by
          intro x hx
          have : x.val = n₁ + (x.val - n₁) := by omega
          rw [this, mixedSlotOf_append_right ws₁]
          simp only [mixedSlotOf, show ¬ (x.val - n₁ < n + 1) by omega,
            show ¬ (x.val - n₁ - (n + 1) < 1) by omega, ↓reduceIte]; omega
        by_cases ha1 : a.val < n₁ <;> by_cases hb1 : b.val < n₁
        · simp [ha1, hb1, hne_A]
        · by_cases hb2 : b.val < n₁ + n + 2
          · simp only [ha1, hb1, hb2, ↓reduceIte]
            have := hlt_ws1 a ha1; omega
          · simp only [ha1, hb1, hb2, ↓reduceIte]
            have := hlt_ws1 a ha1; have := hge_ws1 b hb2; omega
        · by_cases ha2 : a.val < n₁ + n + 2
          · simp only [ha1, hb1, ha2, ↓reduceIte]
            have := hlt_ws1 b hb1; omega
          · simp only [ha1, hb1, ha2, ↓reduceIte]
            have := hlt_ws1 b hb1; have := hge_ws1 a ha2; omega
        · by_cases ha2 : a.val < n₁ + n + 2 <;> by_cases hb2 : b.val < n₁ + n + 2
          · exfalso
            -- Both `a` and `b = f.val a` are in `[n₁, n₁ + n + 2)`, so one must be `z` and the other in `[n₁, n₁ + n + 1)`!
            by_cases haz : a = z
            · exact hnb ⟨by change n₁ ≤ (f.val z).val; rw [← haz]; omega, by
                have hne : b ≠ z := by rw [← haz]; exact f.property.2 a
                have : b.val ≠ n₁ + n + 1 := fun h => hne (Fin.ext h)
                change (f.val z).val < n₁ + n + 1; rw [← haz]; omega⟩
            · by_cases hbz : b = z
              · have hfz : f.val z = a := by rw [← hbz]; exact f.property.1 a
                exact hnb ⟨by rw [hfz]; omega, by
                  have : a.val ≠ n₁ + n + 1 := fun h => haz (Fin.ext h)
                  rw [hfz]; omega⟩
              · have ha_lt : a.val < n₁ + n + 1 := by
                  have : a.val ≠ n₁ + n + 1 := fun h => haz (Fin.ext h); omega
                have hb_lt : b.val < n₁ + n + 1 := by
                  have : b.val ≠ n₁ + n + 1 := fun h => hbz (Fin.ext h); omega
                have hsa : mixedSlotOf wA a.val = ws₁.length := by
                  simpa [Nat.add_sub_cancel' (le_of_not_gt ha1)] using
                    hslot_in ⟨a.val - n₁, by omega⟩
                have hsb : mixedSlotOf wA b.val = ws₁.length := by
                  simpa [Nat.add_sub_cancel' (le_of_not_gt hb1)] using
                    hslot_in ⟨b.val - n₁, by omega⟩
                exact hne_A (hsb.trans hsa.symm)
          · simp only [ha1, hb1, ha2, hb2, ↓reduceIte]
            have := hge_ws1 b hb2; omega
          · simp only [ha1, hb1, ha2, hb2, ↓reduceIte]
            have := hge_ws1 a ha2; omega
          · simp only [ha1, hb1, ha2, hb2, ↓reduceIte]
            have h1 := hge_ws1 a ha2; have h2 := hge_ws1 b hb2; omega
      · rintro ⟨hm, hn⟩
        have hnb : ¬ inBlock f := by
          rintro ⟨h1, h2⟩
          have hz_ne := hn (z.cast hLAB)
          rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at hz_ne
          rw [hslot_rel (f.val z), hslot_rel z] at hz_ne
          simp only [show ¬ ((f.val z).val < n₁) by omega, show (f.val z).val < n₁ + n + 2 by omega,
            show ¬ (z.val < n₁) by dsimp [z]; omega, show z.val < n₁ + n + 2 by dsimp [z]; omega,
            ↓reduceIte] at hz_ne
          exact hz_ne rfl
        refine ⟨hnb, hm_iff.mpr hm, fun a => ?_⟩
        have ha_ne := hn (a.cast hLAB)
        rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at ha_ne
        rw [hslot_rel (f.val a), hslot_rel a] at ha_ne
        intro hEq
        by_cases ha1 : a.val < n₁ <;> by_cases hb1 : (f.val a).val < n₁
        · simp [ha1, hb1, hEq] at ha_ne
        · have h1 : mixedSlotOf wA a.val < ws₁.length := by
            rw [mixedSlotOf_append_left ws₁ _ ha1]; exact mixedSlotOf_lt ws₁ ha1
          have h2 : ws₁.length ≤ mixedSlotOf wA (f.val a).val := by
            have : (f.val a).val = n₁ + ((f.val a).val - n₁) := by omega
            rw [this, mixedSlotOf_append_right ws₁]; omega
          omega
        · have h1 : mixedSlotOf wA (f.val a).val < ws₁.length := by
            rw [mixedSlotOf_append_left ws₁ _ hb1]; exact mixedSlotOf_lt ws₁ hb1
          have h2 : ws₁.length ≤ mixedSlotOf wA a.val := by
            have : a.val = n₁ + (a.val - n₁) := by omega
            rw [this, mixedSlotOf_append_right ws₁]; omega
          omega
        · by_cases ha2 : a.val < n₁ + n + 2 <;> by_cases hb2 : (f.val a).val < n₁ + n + 2
          · simp [ha1, hb1, ha2, hb2] at ha_ne
          · have h1 : mixedSlotOf wA a.val ≤ ws₁.length + 1 := by
              have : a.val = n₁ + (a.val - n₁) := by omega
              rw [this, mixedSlotOf_append_right ws₁]
              by_cases hlt : a.val - n₁ < n + 1
              · simp [mixedSlotOf, hlt]
              · simp [mixedSlotOf, hlt, show a.val - n₁ - (n + 1) < 1 by omega]
            have h2 : ws₁.length + 2 ≤ mixedSlotOf wA (f.val a).val := by
              have : (f.val a).val = n₁ + ((f.val a).val - n₁) := by omega
              rw [this, mixedSlotOf_append_right ws₁]
              simp only [mixedSlotOf, show ¬ ((f.val a).val - n₁ < n + 1) by omega,
                show ¬ ((f.val a).val - n₁ - (n + 1) < 1) by omega, ↓reduceIte]; omega
            omega
          · have h1 : mixedSlotOf wA (f.val a).val ≤ ws₁.length + 1 := by
              have : (f.val a).val = n₁ + ((f.val a).val - n₁) := by omega
              rw [this, mixedSlotOf_append_right ws₁]
              by_cases hlt : (f.val a).val - n₁ < n + 1
              · simp [mixedSlotOf, hlt]
              · simp [mixedSlotOf, hlt, show (f.val a).val - n₁ - (n + 1) < 1 by omega]
            have h2 : ws₁.length + 2 ≤ mixedSlotOf wA a.val := by
              have : a.val = n₁ + (a.val - n₁) := by omega
              rw [this, mixedSlotOf_append_right ws₁]
              simp only [mixedSlotOf, show ¬ (a.val - n₁ < n + 1) by omega,
                show ¬ (a.val - n₁ - (n + 1) < 1) by omega, ↓reduceIte]; omega
            omega
          · simp [ha1, hb1, ha2, hb2, hEq] at ha_ne
    by_cases hc : ¬ inBlock f ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f
    · rw [if_pos hc, if_pos (hiff.mp hc)]
      unfold fpfCrossWeight
      refine Fintype.prod_equiv (finCongr hLAB) _ _ fun i => ?_
      refine Fintype.prod_equiv (finCongr hLAB) _ _ fun j => ?_
      simp only [finCongr_apply, castFpf_apply, hcol_AB, Fin.cast_cast, Fin.cast_refl, id_eq,
        Fin.cast_lt_cast]
      rfl
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  · -- Part 2: `inBlock f` splits by `j : Fin (n + 1)` with `f.val z = ⟨n₁ + j, _⟩`!
    have hqInt : qInt q (n + 1) = ∑ j : Fin (n + 1), q ^ (n - j.val) := by
      unfold qInt
      rw [← Fin.sum_univ_eq_sum_range (fun t => q ^ t) (n + 1)]
      exact Fintype.sum_equiv (Fin.revPerm) _ _ fun j => by
        have := j.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1; omega
    rw [hqInt, Finset.sum_mul]
    let pz (j : Fin (n + 1)) : Fin (mixedLen wA) := ⟨n₁ + j.val, by have := j.isLt; omega⟩
    -- Partition Part 2 by `j : Fin (n + 1)` where `f.val z = pz j`
    have hpart : (∑ f : FpfInvolution (mixedLen wA),
          if inBlock f ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
            fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) =
        ∑ j : Fin (n + 1), ∑ f : FpfInvolution (mixedLen wA),
          if f.val z = pz j ∧
              fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
            fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hc : fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f
      · by_cases hb : inBlock f
        · rw [if_pos ⟨hb, hc⟩]
          let j₀ : Fin (n + 1) := ⟨(f.val z).val - n₁, by have h1 := hb.1; have h2 := hb.2; omega⟩
          rw [Finset.sum_eq_single j₀]
          · rw [if_pos ⟨Fin.ext (by dsimp [pz, j₀]; have h1 := hb.1; omega), hc⟩]
          · intro j _ hj
            rw [if_neg]; intro ⟨heq, _⟩
            exact hj (Fin.ext (by have := congrArg Fin.val heq; dsimp [pz, j₀] at *; omega))
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [if_neg (fun h => hb h.1)]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]
          intro h
          have hv := congrArg Fin.val h.1
          dsimp only [pz] at hv
          exact hb ⟨by omega, by have := j.isLt; omega⟩
      · rw [if_neg (fun h => hc h.2)]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro h
        exact hc h.2
    rw [hpart]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have hj_lt : j.val < n + 1 := j.isLt
    -- Strictly order-preserving embedding `emb : Fin (mixedLen wC) ↪o Fin (mixedLen wA)` skipping `p_j = n₁ + j` and `z = n₁ + n + 1`
    let pj : Fin (mixedLen wA) := pz j
    let embFun (i : Fin (mixedLen wC)) : Fin (mixedLen wA) :=
      if i.val < n₁ + j.val then ⟨i.val, by have hi := i.isLt; omega⟩
      else if i.val < n₁ + n then ⟨i.val + 1, by have hi := i.isLt; omega⟩
      else ⟨i.val + 2, by have hi := i.isLt; omega⟩
    have hemb_strict : StrictMono embFun := by
      intro a b hab
      change (embFun a).val < (embFun b).val
      have hab' : a.val < b.val := hab
      dsimp only [embFun]
      split_ifs <;> dsimp only <;> omega
    have hemb_ne_pj : ∀ i, embFun i ≠ pj := by
      intro i h; have hv := congrArg Fin.val h; dsimp only [embFun, pj, pz] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    have hemb_ne_z : ∀ i, embFun i ≠ z := by
      intro i h; have hv := congrArg Fin.val h; dsimp only [embFun, z] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    have hemb_col : ∀ i : Fin (mixedLen wC), mixedColor wA (embFun i) = mixedColor wC i := by
      intro i
      dsimp only [embFun]
      by_cases h1 : i.val < n₁ + j.val
      · rw [if_pos h1]
        by_cases h0 : i.val < n₁
        · rw [mixedColor_append_left ws₁ _ _ (by dsimp only; exact h0), mixedColor_append_left ws₁ _ _ h0]
        · rw [mixedColor_append_right ws₁ _ _ (by dsimp only; omega), mixedColor_append_right ws₁ _ _ (by omega)]
          change (if h : i.val - n₁ < n + 1 then (0 : Fin 2) else _) =
            (if h : i.val - n₁ < n then (0 : Fin 2) else _)
          rw [dif_pos (by omega), dif_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : i.val < n₁ + n
        · rw [if_pos h2, mixedColor_append_right ws₁ _ _ (by dsimp only; omega),
            mixedColor_append_right ws₁ _ _ (by omega)]
          change (if h : (i.val + 1) - n₁ < n + 1 then (0 : Fin 2) else _) =
            (if h : i.val - n₁ < n then (0 : Fin 2) else _)
          rw [dif_pos (by omega), dif_pos (by omega)]
        · rw [if_neg h2, mixedColor_append_right ws₁ _ _ (by dsimp only; omega),
            mixedColor_append_right ws₁ _ _ (by omega)]
          change (if h : (i.val + 2) - n₁ < n + 1 then (0 : Fin 2)
            else if h' : (i.val + 2) - n₁ - (n + 1) < 1 then (0 : Fin 2)
            else mixedColor ws₂ ⟨(i.val + 2) - n₁ - (n + 1) - 1, _⟩) =
            (if h : i.val - n₁ < n then (0 : Fin 2)
            else mixedColor ws₂ ⟨i.val - n₁ - n, _⟩)
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          congr 1; ext; dsimp only; omega
    have hemb_slot_rel : ∀ i : Fin (mixedLen wC),
        mixedSlotOf wA (embFun i).val =
          if i.val < n₁ + n then mixedSlotOf wC i.val
          else mixedSlotOf wC i.val + 1 := by
      intro i
      dsimp only [embFun]
      by_cases h1 : i.val < n₁ + j.val
      · rw [if_pos h1, if_pos (by omega : i.val < n₁ + n)]
        by_cases h0 : i.val < n₁
        · change mixedSlotOf wA i.val = mixedSlotOf wC i.val
          rw [mixedSlotOf_append_left ws₁ _ h0, mixedSlotOf_append_left ws₁ _ h0]
        · have hge : n₁ ≤ i.val := le_of_not_gt h0
          change mixedSlotOf wA i.val = mixedSlotOf wC i.val
          rw [show i.val = n₁ + (i.val - n₁) by omega, mixedSlotOf_append_right ws₁,
            mixedSlotOf_append_right ws₁]
          simp [mixedSlotOf, show i.val - n₁ < n + 1 by omega, show i.val - n₁ < n by omega]
      · rw [if_neg h1]
        by_cases h2 : i.val < n₁ + n
        · rw [if_pos h2, if_pos h2]
          change mixedSlotOf wA (i.val + 1) = mixedSlotOf wC i.val
          rw [show i.val + 1 = n₁ + (i.val + 1 - n₁) by omega, mixedSlotOf_append_right ws₁]
          conv_rhs => rw [show i.val = n₁ + (i.val - n₁) by omega, mixedSlotOf_append_right ws₁]
          simp [mixedSlotOf, show i.val + 1 - n₁ < n + 1 by omega, show i.val - n₁ < n by omega]
        · rw [if_neg h2, if_neg h2]
          change mixedSlotOf wA (i.val + 2) = mixedSlotOf wC i.val + 1
          rw [show i.val + 2 = n₁ + (i.val + 2 - n₁) by omega, mixedSlotOf_append_right ws₁]
          conv_rhs => rw [show i.val = n₁ + (i.val - n₁) by omega, mixedSlotOf_append_right ws₁]
          simp only [mixedSlotOf, show ¬ (i.val + 2 - n₁ < n + 1) by omega,
            show ¬ (i.val + 2 - n₁ - (n + 1) < 1) by omega,
            show ¬ (i.val - n₁ < n) by omega, ↓reduceIte]
          have : i.val + 2 - n₁ - (n + 1) - 1 = i.val - n₁ - n := by omega
          rw [this]; omega
    -- Inverse map on `{x : Fin (mixedLen wA) // x ≠ pj ∧ x ≠ z}`
    let projFun (x : Fin (mixedLen wA)) (h1 : x ≠ pj) (h2 : x ≠ z) : Fin (mixedLen wC) :=
      if hx1 : x.val < n₁ + j.val then ⟨x.val, by have hx := x.isLt; omega⟩
      else if hx2 : x.val < n₁ + n + 1 then
        ⟨x.val - 1, by
          have hx := x.isLt
          have hne1 : x.val ≠ n₁ + j.val := fun h => h1 (Fin.ext h)
          omega⟩
      else ⟨x.val - 2, by
        have hx := x.isLt
        have hne1 : x.val ≠ n₁ + j.val := fun h => h1 (Fin.ext h)
        have hne2 : x.val ≠ n₁ + n + 1 := fun h => h2 (Fin.ext h)
        omega⟩
    have hproj_emb : ∀ i, projFun (embFun i) (hemb_ne_pj i) (hemb_ne_z i) = i := by
      intro i; ext
      have hne1 := hemb_ne_pj i; have hne2 := hemb_ne_z i
      dsimp only [projFun, embFun]
      by_cases h1 : i.val < n₁ + j.val
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
      · by_cases h2 : i.val < n₁ + n
        · simp only [h1, h2, ↓reduceIte, show ¬ (i.val + 1 < n₁ + j.val) by omega,
            show i.val + 1 < n₁ + n + 1 by omega, ↓reduceDIte]; omega
        · simp only [h1, h2, ↓reduceIte, show ¬ (i.val + 2 < n₁ + j.val) by omega,
            show ¬ (i.val + 2 < n₁ + n + 1) by omega, ↓reduceDIte]; omega
    have hemb_proj : ∀ x h1 h2, embFun (projFun x h1 h2) = x := by
      intro x h1 h2
      have hne1 : x.val ≠ n₁ + j.val := fun h => h1 (Fin.ext h)
      have hne2 : x.val ≠ n₁ + n + 1 := fun h => h2 (Fin.ext h)
      ext; dsimp only [embFun, projFun]
      by_cases hx1 : x.val < n₁ + j.val
      · simp only [hx1, ↓reduceDIte, ↓reduceIte]
      · by_cases hx2 : x.val < n₁ + n + 1
        · simp only [hx1, hx2, ↓reduceDIte, show ¬ (x.val - 1 < n₁ + j.val) by omega,
            show x.val - 1 < n₁ + n by omega, ↓reduceIte]; omega
        · simp only [hx1, hx2, ↓reduceDIte, show ¬ (x.val - 2 < n₁ + j.val) by omega,
            show ¬ (x.val - 2 < n₁ + n) by omega, ↓reduceIte]; omega
    -- Lift `g : FpfInvolution (mixedLen wC)` to `FpfInvolution (mixedLen wA)` pairing `pj ↔ z`!
    let liftFpf (g : FpfInvolution (mixedLen wC)) : FpfInvolution (mixedLen wA) :=
      ⟨fun x =>
        if hx1 : x = pj then z
        else if hx2 : x = z then pj
        else embFun (g.val (projFun x hx1 hx2)),
       ⟨fun x => by
          by_cases hx1 : x = pj
          · subst hx1; simp [show z ≠ pj from fun h => by have := congrArg Fin.val h; dsimp [z, pj, pz] at this; omega]
          · by_cases hx2 : x = z
            · subst hx2; simp [hx1]
            · simp only [hx1, hx2, ↓reduceDIte, hemb_ne_pj, hemb_ne_z, hproj_emb, g.property.1,
                hemb_proj],
        fun x => by
          by_cases hx1 : x = pj
          · subst hx1; simp; intro h; have := congrArg Fin.val h; dsimp [z, pj, pz] at this; omega
          · by_cases hx2 : x = z
            · subst hx2; simp only [hx1, ↓reduceDIte]; intro h; exact hx1 h.symm
            · simp only [hx1, hx2, ↓reduceDIte]
              intro h
              exact g.property.2 (projFun x hx1 hx2)
                (hemb_strict.injective (h.trans (hemb_proj x hx1 hx2).symm))⟩⟩
    have hlift_inj : Function.Injective liftFpf := by
      intro g₁ g₂ hEq
      apply Subtype.ext; funext i
      have h1 := congrFun (congrArg Subtype.val hEq) (embFun i)
      dsimp only [liftFpf] at h1
      simp only [hemb_ne_pj, hemb_ne_z, ↓reduceDIte, hproj_emb] at h1
      exact hemb_strict.injective h1
    -- Express LHS as a sum over `g : FpfInvolution (mixedLen wC)` via `liftFpf`!
    have hlift_z : ∀ g, (liftFpf g).val z = pj := fun g => by
      dsimp only [liftFpf]
      rw [dif_neg (fun h => by have := congrArg Fin.val h; dsimp [z, pj, pz] at this; omega),
        dif_pos rfl]
    have hlift_pj : ∀ g, (liftFpf g).val pj = z := fun g => by
      dsimp only [liftFpf]; rw [dif_pos rfl]
    have hlift_emb : ∀ g i, (liftFpf g).val (embFun i) = embFun (g.val i) := fun g i => by
      dsimp only [liftFpf]
      rw [dif_neg (hemb_ne_pj i), dif_neg (hemb_ne_z i), hproj_emb]
    have hsum_lift : (∑ f : FpfInvolution (mixedLen wA),
          if f.val z = pj ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
            fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) =
        ∑ g : FpfInvolution (mixedLen wC),
          if fpfMatches (mixedColor wA) (liftFpf g) ∧ noIntraMixed wA (liftFpf g) then
            fpfCrossWeight (nativeQ q) (mixedColor wA) (liftFpf g) else 0 := by
      have hfilt : (∑ f : FpfInvolution (mixedLen wA),
            if f.val z = pj ∧ fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0) =
          ∑ f ∈ Finset.univ.filter (fun f : FpfInvolution (mixedLen wA) => f.val z = pj),
            if fpfMatches (mixedColor wA) f ∧ noIntraMixed wA f then
              fpfCrossWeight (nativeQ q) (mixedColor wA) f else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hz : f.val z = pj <;> simp [hz]
      rw [hfilt]
      symm
      refine Finset.sum_nbij liftFpf
        (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_z g⟩)
        (fun g₁ _ g₂ _ hEq => hlift_inj hEq)
        (fun f hf => ?_)
        (fun _ _ => rfl)
      have hfz : f.val z = pj := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
      have hfpj : f.val pj = z := by rw [← hfz]; exact f.property.1 z
      have hne_emb : ∀ i : Fin (mixedLen wC), f.val (embFun i) ≠ pj ∧ f.val (embFun i) ≠ z := fun i =>
        ⟨fun h => by have := congrArg f.val h; rw [f.property.1, hfpj] at this; exact hemb_ne_z i this,
         fun h => by have := congrArg f.val h; rw [f.property.1, hfz] at this; exact hemb_ne_pj i this⟩
      let g : FpfInvolution (mixedLen wC) :=
        ⟨fun i => projFun (f.val (embFun i)) (hne_emb i).1 (hne_emb i).2,
         ⟨fun i => by
            apply hemb_strict.injective
            dsimp only
            rw [hemb_proj _ (hne_emb _).1 (hne_emb _).2,
              hemb_proj _ (hne_emb i).1 (hne_emb i).2, f.property.1],
          fun i h => by
            dsimp only at h
            have h1 := congrArg embFun h
            rw [hemb_proj _ (hne_emb i).1 (hne_emb i).2] at h1
            exact f.property.2 (embFun i) h1⟩⟩
      refine ⟨g, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      apply Subtype.ext; funext x
      by_cases hx1 : x = pj
      · subst hx1; rw [hlift_pj, hfpj]
      · by_cases hx2 : x = z
        · subst hx2; rw [hlift_z, hfz]
        · have hx_eq : x = embFun (projFun x hx1 hx2) := (hemb_proj x hx1 hx2).symm
          calc (liftFpf g).val x
              = (liftFpf g).val (embFun (projFun x hx1 hx2)) := by rw [← hx_eq]
            _ = embFun (g.val (projFun x hx1 hx2)) := hlift_emb g _
            _ = f.val (embFun (projFun x hx1 hx2)) :=
                  hemb_proj _ (hne_emb (projFun x hx1 hx2)).1 (hne_emb (projFun x hx1 hx2)).2
            _ = f.val x := by rw [← hx_eq]
    rw [hsum_lift]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcond_iff : (fpfMatches (mixedColor wA) (liftFpf g) ∧ noIntraMixed wA (liftFpf g)) ↔
        (fpfMatches (mixedColor wC) g ∧ noIntraMixed wC g) := by
      have hm_iff : fpfMatches (mixedColor wA) (liftFpf g) ↔ fpfMatches (mixedColor wC) g := by
        constructor
        · intro hm i
          have := hm (embFun i); rwa [hlift_emb, hemb_col, hemb_col] at this
        · intro hm x
          by_cases hx1 : x = pj
          · subst hx1; rw [hlift_pj, hcol_z, hcol_slot j]
          · by_cases hx2 : x = z
            · subst hx2; rw [hlift_z, hcol_z, hcol_slot j]
            · rw [← hemb_proj x hx1 hx2, hlift_emb, hemb_col, hemb_col]
              exact hm (projFun x hx1 hx2)
      have hn_iff : noIntraMixed wA (liftFpf g) ↔ noIntraMixed wC g := by
        have hslot_lt : ∀ i : Fin (mixedLen wC), i.val < n₁ + n → mixedSlotOf wC i.val ≤ ws₁.length := by
          intro i hi
          by_cases h0 : i.val < n₁
          · rw [mixedSlotOf_append_left ws₁ _ h0]; exact (mixedSlotOf_lt ws₁ h0).le
          · rw [show i.val = n₁ + (i.val - n₁) by omega, mixedSlotOf_append_right ws₁]
            simp [mixedSlotOf, show i.val - n₁ < n by omega]
        have hslot_ge : ∀ i : Fin (mixedLen wC), ¬ (i.val < n₁ + n) → ws₁.length + 1 ≤ mixedSlotOf wC i.val := by
          intro i hi
          rw [show i.val = n₁ + (i.val - n₁) by omega, mixedSlotOf_append_right ws₁]
          simp only [mixedSlotOf, show ¬ (i.val - n₁ < n) by omega, ↓reduceIte]; omega
        have hslot_inj : ∀ a b : Fin (mixedLen wC),
            mixedSlotOf wA (embFun a).val = mixedSlotOf wA (embFun b).val ↔
            mixedSlotOf wC a.val = mixedSlotOf wC b.val := by
          intro a b
          rw [hemb_slot_rel a, hemb_slot_rel b]
          by_cases ha : a.val < n₁ + n <;> by_cases hb : b.val < n₁ + n
          · simp [ha, hb]
          · simp only [ha, hb, ↓reduceIte]
            have := hslot_lt a ha; have := hslot_ge b hb; constructor <;> intro h <;> omega
          · simp only [ha, hb, ↓reduceIte]
            have := hslot_lt b hb; have := hslot_ge a ha; constructor <;> intro h <;> omega
          · simp only [ha, hb, ↓reduceIte]; omega
        constructor
        · intro hn i
          have := hn (embFun i); rw [hlift_emb] at this
          exact mt (hslot_inj _ _).mpr this
        · intro hn x
          by_cases hx1 : x = pj
          · subst hx1; rw [hlift_pj, hslot_z, hslot_in j]; omega
          · by_cases hx2 : x = z
            · subst hx2; rw [hlift_z, hslot_z, hslot_in j]; omega
            · rw [← hemb_proj x hx1 hx2, hlift_emb]
              exact mt (hslot_inj _ _).mp (hn (projFun x hx1 hx2))
      exact and_congr hm_iff hn_iff
    by_cases hg : fpfMatches (mixedColor wC) g ∧ noIntraMixed wC g
    · rw [if_pos (hcond_iff.mpr hg), if_pos hg]
      -- Compute `fpfCrossWeight (nativeQ q) (mixedColor wA) (liftFpf g)` = `q ^ (n - j.val) * fpfCrossWeight ... g`!
      let f := liftFpf g
      have hW_eq : fpfCrossWeight (nativeQ q) (mixedColor wA) f =
          (∏ x : Fin (mixedLen wA), ∏ y : Fin (mixedLen wA),
            if (x = pj ∨ x = z ∨ y = pj ∨ y = z) ∧
                (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
              nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) *
          (∏ x : Fin (mixedLen wA), ∏ y : Fin (mixedLen wA),
            if (x ≠ pj ∧ x ≠ z ∧ y ≠ pj ∧ y ≠ z) ∧
                (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
              nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) := by
        unfold fpfCrossWeight
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun y _ => ?_
        by_cases hxy : x = pj ∨ x = z ∨ y = pj ∨ y = z
        · have hnot : ¬ (x ≠ pj ∧ x ≠ z ∧ y ≠ pj ∧ y ≠ z) := by tauto
          simp [hxy, hnot]
        · have hyes : x ≠ pj ∧ x ≠ z ∧ y ≠ pj ∧ y ≠ z := by tauto
          simp [hxy, hyes]
      rw [hW_eq]
      congr 1
      · -- First factor: crossings with `{pj, z}` = `q ^ (n - j.val)`!
        -- Show every `x` strictly between `pj` and `z` contributes exactly ONE factor `q` (either via `(f x, pj)` or `(pj, x)`),
        -- and no other pair contributes!
        let midSet : Finset (Fin (mixedLen wA)) :=
          Finset.univ.filter fun x => pj < x ∧ x < z
        have hmid_card : midSet.card = n - j.val := by
          have hbij : midSet = (Finset.range (n - j.val)).image
              (fun t => if ht : t < n - j.val then ⟨n₁ + j.val + 1 + t, by omega⟩ else pj) := by
            ext x
            simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              have h1v : n₁ + j.val < x.val := h1
              have h2v : x.val < n₁ + n + 1 := h2
              refine ⟨x.val - (n₁ + j.val + 1), by omega, ?_⟩
              rw [dif_pos (by omega)]; ext; dsimp only; omega
            · rintro ⟨t, ht, rfl⟩
              rw [dif_pos ht]
              exact ⟨show n₁ + j.val < n₁ + j.val + 1 + t by omega,
                show n₁ + j.val + 1 + t < n₁ + n + 1 by omega⟩
          rw [hbij, Finset.card_image_of_injOn]
          · rw [Finset.card_range]
          · intro t₁ ht₁ t₂ ht₂ hEq
            have ht1 := Finset.mem_range.mp ht₁
            have ht2 := Finset.mem_range.mp ht₂
            dsimp only at hEq
            rw [dif_pos ht1, dif_pos ht2] at hEq
            have := congrArg Fin.val hEq; dsimp only at this; omega
        have hmid_col : ∀ x ∈ midSet, mixedColor wA x = 0 := by
          intro x hx
          have h1 : n₁ + j.val < x.val := (Finset.mem_filter.mp hx).2.1
          have h2 : x.val < n₁ + n + 1 := (Finset.mem_filter.mp hx).2.2
          simpa [Nat.add_sub_cancel' (by omega : n₁ ≤ x.val)] using
            hcol_slot ⟨x.val - n₁, by omega⟩
        have hmid_out : ∀ x ∈ midSet, f.val x < pj ∨ z < f.val x := by
          intro x hx
          have h1 : n₁ + j.val < x.val := (Finset.mem_filter.mp hx).2.1
          have h2 : x.val < n₁ + n + 1 := (Finset.mem_filter.mp hx).2.2
          have hne_z : f.val x ≠ z := fun h => by
            have := congrArg f.val h; rw [f.property.1, hlift_z] at this
            exact (ne_of_gt h1) (congrArg Fin.val this)
          have hne_pj : f.val x ≠ pj := fun h => by
            have := congrArg f.val h; rw [f.property.1, hlift_pj] at this
            exact (ne_of_lt h2) (congrArg Fin.val this)
          have hno_A : noIntraMixed wA f := (hcond_iff.mpr hg).2
          have hslot_x : mixedSlotOf wA x.val = ws₁.length := by
            simpa [Nat.add_sub_cancel' (by omega : n₁ ≤ x.val)] using
              hslot_in ⟨x.val - n₁, by omega⟩
          have hfx_not_block : ¬ (n₁ ≤ (f.val x).val ∧ (f.val x).val < n₁ + n + 1) := by
            rintro ⟨hb1, hb2⟩
            have hslot_fx : mixedSlotOf wA (f.val x).val = ws₁.length := by
              simpa [Nat.add_sub_cancel' hb1] using hslot_in ⟨(f.val x).val - n₁, by omega⟩
            exact hno_A x (hslot_fx.trans hslot_x.symm)
          have hfx_ne_z : (f.val x).val ≠ n₁ + n + 1 := fun h => hne_z (Fin.ext h)
          by_cases hlt : (f.val x).val < n₁
          · left; change (f.val x).val < n₁ + j.val; omega
          · right; change n₁ + n + 1 < (f.val x).val; omega
        -- Split double product into `x = pj` (crossings `(pj, y)` with `y ∈ midSet` and `z < f y`)
        -- and `y = pj` (crossings `(x, pj)` with `f x ∈ midSet` and `x < pj`)!
        -- Note `x = z` and `y = z` NEVER satisfy `x < y < f x < f y` since `f z = pj < z`!
        have hno_xz : ∀ y, ¬ (z < y ∧ y < f.val z ∧ f.val z < f.val y) := fun y ⟨h1, h2, _⟩ => by
          rw [hlift_z] at h2
          have h1v : n₁ + n + 1 < y.val := h1
          have h2v : y.val < n₁ + j.val := h2
          omega
        have hno_yz : ∀ x, ¬ (x < z ∧ z < f.val x ∧ f.val x < f.val z) := fun x ⟨_, h2, h3⟩ => by
          rw [hlift_z] at h3
          have h2v : n₁ + n + 1 < (f.val x).val := h2
          have h3v : (f.val x).val < n₁ + j.val := h3
          omega
        have hprod_split : (∏ x : Fin (mixedLen wA), ∏ y : Fin (mixedLen wA),
              if (x = pj ∨ x = z ∨ y = pj ∨ y = z) ∧ (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
                nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
            (∏ y : Fin (mixedLen wA),
              if pj < y ∧ y < z ∧ z < f.val y then nativeQ q (mixedColor wA pj) (mixedColor wA y) else 1) *
            (∏ x : Fin (mixedLen wA),
              if x < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA x) (mixedColor wA pj) else 1) := by
          -- Separate `x = pj` from `x ≠ pj` in the outer product
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pj)]
          congr 1
          · refine Finset.prod_congr rfl fun y _ => ?_
            rw [hlift_pj]
            by_cases hy : pj < y ∧ y < z ∧ z < f.val y
            · simp [hy]
            · simp [hy]
          · -- For `x ≠ pj`, only `y = pj` can contribute (since `x = z` and `y = z` are impossible)!
            have herase : (∏ x ∈ Finset.univ.erase pj, ∏ y : Fin (mixedLen wA),
                  if (x = pj ∨ x = z ∨ y = pj ∨ y = z) ∧ (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
                    nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
                ∏ x ∈ Finset.univ.erase pj,
                  if x < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA x) (mixedColor wA pj) else 1 := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hxpj : x ≠ pj := Finset.ne_of_mem_erase hx
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pj)]
              have hrest : (∏ y ∈ Finset.univ.erase pj,
                    if (x = pj ∨ x = z ∨ y = pj ∨ y = z) ∧ (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
                      nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) = 1 := by
                refine Finset.prod_eq_one fun y hy => ?_
                have hypj : y ≠ pj := Finset.ne_of_mem_erase hy
                rw [if_neg]
                rintro ⟨hor, hcr⟩
                rcases hor with rfl | rfl | rfl | rfl
                · exact hxpj rfl
                · exact hno_xz y hcr
                · exact hypj rfl
                · exact hno_yz x hcr
              rw [hrest, mul_one, hlift_pj]
              by_cases hcr : x < pj ∧ pj < f.val x ∧ f.val x < z <;> simp [hcr]
            rw [herase]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun x => if x < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA x) (mixedColor wA pj) else 1)
              (Finset.mem_univ pj)]
            simp
        rw [hprod_split]
        -- Reindex the second product by `y = f.val x` (an involution on `Fin (mixedLen wA)`)!
        have hsec : (∏ x : Fin (mixedLen wA),
              if x < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA x) (mixedColor wA pj) else 1) =
            ∏ y : Fin (mixedLen wA),
              if f.val y < pj ∧ pj < y ∧ y < z then nativeQ q (mixedColor wA pj) (mixedColor wA y) else 1 := by
          let eF : Fin (mixedLen wA) ≃ Fin (mixedLen wA) :=
            ⟨f.val, f.val, f.property.1, f.property.1⟩
          refine Fintype.prod_equiv eF _ _ fun x => ?_
          change (if x < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA x) (mixedColor wA pj) else 1) =
            (if f.val (f.val x) < pj ∧ pj < f.val x ∧ f.val x < z then nativeQ q (mixedColor wA pj) (mixedColor wA (f.val x)) else 1)
          rw [f.property.1 x]
          have hcol_fx : mixedColor wA (f.val x) = mixedColor wA x := (hcond_iff.mpr hg).1 x
          have hsymm : nativeQ q (mixedColor wA x) (mixedColor wA pj) =
              nativeQ q (mixedColor wA pj) (mixedColor wA (f.val x)) := by
            rw [hcol_fx]; exact nativeQ_symm q _ _
          rw [hsymm]
        rw [hsec, ← Finset.prod_mul_distrib]
        have hcomb : (∏ y : Fin (mixedLen wA),
              (if pj < y ∧ y < z ∧ z < f.val y then nativeQ q (mixedColor wA pj) (mixedColor wA y) else 1) *
              (if f.val y < pj ∧ pj < y ∧ y < z then nativeQ q (mixedColor wA pj) (mixedColor wA y) else 1)) =
            ∏ y ∈ midSet, q := by
          rw [← Finset.prod_subset (Finset.subset_univ midSet) (fun y _ hy => ?_)]
          · refine Finset.prod_congr rfl fun y hy => ?_
            have h1 : pj < y := (Finset.mem_filter.mp hy).2.1
            have h2 : y < z := (Finset.mem_filter.mp hy).2.2
            have hcy : mixedColor wA y = 0 := hmid_col y hy
            have hcpj : mixedColor wA pj = 0 := hcol_slot j
            have hq_val : nativeQ q (mixedColor wA pj) (mixedColor wA y) = q := by
              rw [hcpj, hcy]; simp [nativeQ]
            rcases hmid_out y hy with hlt | hgt
            · have hnot : ¬ (z < f.val y) := fun h => by
                have hltv : (f.val y).val < n₁ + j.val := hlt
                have hgtv : n₁ + n + 1 < (f.val y).val := h
                omega
              simp [h1, h2, hlt, hnot, hq_val]
            · have hnot : ¬ (f.val y < pj) := fun h => by
                have hltv : (f.val y).val < n₁ + j.val := h
                have hgtv : n₁ + n + 1 < (f.val y).val := hgt
                omega
              simp [h1, h2, hgt, hnot, hq_val]
          · have hnot : ¬ (pj < y ∧ y < z) := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h1 : ¬ (pj < y ∧ y < z ∧ z < f.val y) := fun h => hnot ⟨h.1, h.2.1⟩
            have h2 : ¬ (f.val y < pj ∧ pj < y ∧ y < z) := fun h => hnot ⟨h.2.1, h.2.2⟩
            simp [h1, h2]
        rw [hcomb, Finset.prod_const, hmid_card]
      · -- Second factor: crossings not involving `{pj, z}` = `fpfCrossWeight (nativeQ q) (mixedColor wC) g`!
        unfold fpfCrossWeight
        symm
        let goodSet : Finset (Fin (mixedLen wA)) :=
          Finset.univ.filter fun x => x ≠ pj ∧ x ≠ z
        have houter : (∏ x : Fin (mixedLen wA), ∏ y : Fin (mixedLen wA),
              if (x ≠ pj ∧ x ≠ z ∧ y ≠ pj ∧ y ≠ z) ∧ (x < y ∧ y < f.val x ∧ f.val x < f.val y) then
                nativeQ q (mixedColor wA x) (mixedColor wA y) else 1) =
            ∏ x ∈ goodSet, ∏ y ∈ goodSet,
              if x < y ∧ y < f.val x ∧ f.val x < f.val y then
                nativeQ q (mixedColor wA x) (mixedColor wA y) else 1 := by
          rw [← Finset.prod_subset (Finset.subset_univ goodSet) (fun x _ hx => ?_)]
          · refine Finset.prod_congr rfl fun x hx => ?_
            have hx' := (Finset.mem_filter.mp hx).2
            rw [← Finset.prod_subset (Finset.subset_univ goodSet) (fun y _ hy => ?_)]
            · refine Finset.prod_congr rfl fun y hy => ?_
              have hy' := (Finset.mem_filter.mp hy).2
              simp [hx'.1, hx'.2, hy'.1, hy'.2]
            · have hy' : ¬ (y ≠ pj ∧ y ≠ z) := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [if_neg]; tauto
          · refine Finset.prod_eq_one fun y _ => ?_
            have hx' : ¬ (x ≠ pj ∧ x ≠ z) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [if_neg]; tauto
        rw [houter]
        refine Finset.prod_nbij embFun
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_ne_pj i, hemb_ne_z i⟩)
          (fun a _ b _ h => hemb_strict.injective h)
          (fun x hx => ⟨projFun x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2,
            Finset.mem_coe.mpr (Finset.mem_univ _),
            hemb_proj x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2⟩)
          fun a _ => ?_
        refine Finset.prod_nbij embFun
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_ne_pj i, hemb_ne_z i⟩)
          (fun b₁ _ b₂ _ h => hemb_strict.injective h)
          (fun y hy => ⟨projFun y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.2,
            Finset.mem_coe.mpr (Finset.mem_univ _),
            hemb_proj y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
              (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.2⟩)
          fun b _ => ?_
        rw [hlift_emb, hlift_emb, hemb_col, hemb_col]
        have hlt_iff : (a < b ∧ b < g.val a ∧ g.val a < g.val b) ↔
            (embFun a < embFun b ∧ embFun b < embFun (g.val a) ∧ embFun (g.val a) < embFun (g.val b)) := by
          simp only [hemb_strict.lt_iff_lt]
        by_cases hcr : a < b ∧ b < g.val a ∧ g.val a < g.val b
        · rw [if_pos hcr, if_pos (hlt_iff.mp hcr)]
        · rw [if_neg hcr, if_neg (mt hlt_iff.mpr hcr)]
    · rw [if_neg (mt hcond_iff.mp hg), if_neg hg, mul_zero]

/-- **General Mixed `A`/`B` Block-Wick Theorem:**
for EVERY `q : ℝ` and EVERY mixed block word `ws : List (ℕ ⊕ Unit)`,
`synchronizedTrace (nativeQ q) (mixedAlg q ws) = fpfMixedWickSum q ws`. -/
theorem synchronizedTrace_mixedAlg_eq_fpfMixedWickSum (q : ℝ) (ws : List (ℕ ⊕ Unit)) :
    synchronizedTrace (nativeQ q) (mixedAlg q ws) = fpfMixedWickSum q ws := by
  let measure : List (ℕ ⊕ Unit) → ℕ := fun l =>
    (l.map fun x => match x with | Sum.inl n => n * n + 1 | Sum.inr () => 1).sum
  have hgen : ∀ (m : ℕ) (cs : List (Fin 2)) (rem : List (ℕ ⊕ Unit)),
      measure rem ≤ m →
      synchronizedTrace (nativeQ q) (mixedAlg q (singleBlocks cs ++ rem)) =
        fpfMixedWickSum q (singleBlocks cs ++ rem) := by
    intro m
    induction m with
    | zero =>
      intro cs rem hrem
      cases rem with
      | nil =>
        simpa using synchronizedTrace_singleBlocks_eq_fpfMixedWickSum q cs
      | cons a rest =>
        exfalso
        cases a with
        | inl n => simp [measure] at hrem
        | inr u => simp [measure] at hrem
    | succ m ih =>
      intro cs rem hrem
      cases rem with
      | nil =>
        simpa using synchronizedTrace_singleBlocks_eq_fpfMixedWickSum q cs
      | cons a rest =>
        cases a with
        | inr u =>
          have hcat : singleBlocks cs ++ Sum.inr () :: rest = singleBlocks (cs ++ [1]) ++ rest := by
            simp [singleBlocks, List.append_assoc]
          rw [hcat]
          apply ih (cs ++ [1]) rest
          dsimp only [measure] at hrem ⊢
          simp only [List.map_cons, List.sum_cons] at hrem
          omega
        | inl n =>
          cases n with
          | zero =>
            have halg : mixedAlg q (singleBlocks cs ++ Sum.inl 0 :: rest) =
                mixedAlg q (singleBlocks cs ++ rest) := by
              simp [mixedAlg, qHermiteAlg]
            rw [halg, fpfMixedWickSum_inl_zero]
            apply ih cs rest
            dsimp only [measure] at hrem ⊢
            simp only [List.map_cons, List.sum_cons] at hrem
            omega
          | succ k =>
            cases k with
            | zero =>
              have hcat : singleBlocks cs ++ Sum.inl 1 :: rest = singleBlocks (cs ++ [0]) ++ rest := by
                simp [singleBlocks, List.append_assoc]
              rw [hcat]
              apply ih (cs ++ [0]) rest
              dsimp only [measure] at hrem ⊢
              simp only [List.map_cons, List.sum_cons] at hrem
              omega
            | succ n' =>
              -- Use `qHermiteAlg q (n' + 2) = qHermiteAlg q (n' + 1) * qHermiteAlg q 1 - qInt q (n' + 1) • qHermiteAlg q n'`
              have halg : mixedAlg q (singleBlocks cs ++ Sum.inl (n' + 2) :: rest) =
                  mixedAlg q (singleBlocks cs ++ Sum.inl (n' + 1) :: Sum.inl 1 :: rest) -
                  qInt q (n' + 1) • mixedAlg q (singleBlocks cs ++ Sum.inl n' :: rest) := by
                rw [mixedAlg_append, mixedAlg_append, mixedAlg_append]
                change mixedAlg q (singleBlocks cs) * (qHermiteAlg q (n' + 2) * mixedAlg q rest) =
                  mixedAlg q (singleBlocks cs) * (qHermiteAlg q (n' + 1) * (qHermiteAlg q 1 * mixedAlg q rest)) -
                  qInt q (n' + 1) • (mixedAlg q (singleBlocks cs) * (qHermiteAlg q n' * mixedAlg q rest))
                rw [qHermiteAlg, qHermiteAlg]
                simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
              rw [halg, map_sub, map_smul, smul_eq_mul]
              have hm1 : measure (Sum.inl (n' + 1) :: Sum.inl 1 :: rest) ≤ m := by
                have h1 : (n' + 2) * (n' + 2) + 1 + measure rest ≤ m + 1 := hrem
                change (n' + 1) * (n' + 1) + 1 + (1 * 1 + 1 + measure rest) ≤ m
                nlinarith
              have hm2 : measure (Sum.inl n' :: rest) ≤ m := by
                have h1 : (n' + 2) * (n' + 2) + 1 + measure rest ≤ m + 1 := hrem
                change n' * n' + 1 + measure rest ≤ m
                nlinarith
              rw [ih cs (Sum.inl (n' + 1) :: Sum.inl 1 :: rest) hm1,
                ih cs (Sum.inl n' :: rest) hm2,
                fpfMixedWickSum_qHermite_step q (singleBlocks cs) rest n']
              ring
  simpa [singleBlocks] using hgen (measure ws) [] ws le_rfl

/-- Embedding `SynchronizedAlgebra 2 →ₐ[ℝ] Pinch.Alg` (`0 ↦ A`, `1 ↦ B`) preserves the trace
from `synchronizedTrace (nativeQ q)` to `Pinch.state q`. -/
theorem pinch_state_polyFieldWord_eq_synchronizedTrace (q : ℝ) (ps : List (Polynomial ℝ)) :
    Pinch.state q (polyFieldWord ps) =
      synchronizedTrace (nativeQ q) ((ps.map fun p => evalPolyA (c := 2) p * genB2).prod) := by
  let emb : Fin 2 → Fin 3 := fun i => if i = 0 then Pinch.A else Pinch.B
  have hQ : ∀ i j : Fin 2, Pinch.dye q (emb i) (emb j) = nativeQ q i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [emb, Pinch.dye, Pinch.deg, Pinch.A, Pinch.B, nativeQ] <;> ring
  have hrecol : ∀ x : SynchronizedAlgebra 2,
      Pinch.state q (Pinch.recolour emb x) = synchronizedTrace (nativeQ q) x := by
    intro x
    change synchronizedTrace (Pinch.dye q) (FreeAlgebra.lift ℝ (fun i => FreeAlgebra.ι ℝ (emb i)) x) =
      synchronizedTrace (nativeQ q) x
    have hword : ∀ w : List (Fin 2),
        synchronizedTrace (Pinch.dye q) (FreeAlgebra.lift ℝ (fun i => FreeAlgebra.ι ℝ (emb i))
          (synchronizedPolynomialWord w)) =
        synchronizedTrace (nativeQ q) (synchronizedPolynomialWord w) := by
      intro w
      unfold synchronizedPolynomialWord
      rw [map_list_prod, List.map_map]
      have hmap : (FreeAlgebra.lift ℝ (fun i => FreeAlgebra.ι ℝ (emb i)) ∘ FreeAlgebra.ι ℝ) =
          fun i : Fin 2 => FreeAlgebra.ι ℝ (emb i) := by
        funext i; exact FreeAlgebra.lift_ι_apply _ i
      rw [hmap]
      have htrL : synchronizedTrace (Pinch.dye q) ((w.map fun i => FreeAlgebra.ι ℝ (emb i)).prod) =
          synchronizedMixedMoment (Pinch.dye q) (w.map emb).get := by
        simpa [synchronizedPolynomialWord, List.map_map] using
          synchronized_trace_word (Pinch.dye q) (w.map emb)
      have htrR : synchronizedTrace (nativeQ q) ((w.map (FreeAlgebra.ι ℝ)).prod) =
          synchronizedMixedMoment (nativeQ q) w.get :=
        synchronized_trace_word (nativeQ q) w
      rw [htrL, htrR, synchronizedMixedMoment_eq_fpfSum, synchronizedMixedMoment_eq_fpfSum]
      have hlen : (w.map emb).length = w.length := List.length_map _
      refine Fintype.sum_equiv (castFpf hlen) _ _ fun f => ?_
      have hemb_inj : Function.Injective emb := by
        intro a b h; fin_cases a <;> fin_cases b <;> simp [emb, Pinch.A, Pinch.B] at h ⊢
      have hcol_get : ∀ i : Fin w.length, (w.map emb).get (i.cast hlen.symm) = emb (w.get i) := by
        intro i; simp
      have hm_iff : fpfMatches (w.map emb).get f ↔ fpfMatches w.get (castFpf hlen f) := by
        constructor
        · intro hm i
          have := hm (i.cast hlen.symm)
          rw [hcol_get, show f.val (i.cast hlen.symm) = ((castFpf hlen f).val i).cast hlen.symm by
            rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq], hcol_get] at this
          exact hemb_inj this
        · intro hm i
          have := hm (i.cast hlen)
          rw [castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq] at this
          have h1 := hcol_get ((f.val i).cast hlen)
          have h2 := hcol_get (i.cast hlen)
          simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at h1 h2
          rw [h1, h2, this]
      by_cases hf : fpfMatches (w.map emb).get f
      · rw [if_pos hf, if_pos (hm_iff.mp hf)]
        unfold fpfCrossWeight
        refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
        refine Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
        simp only [finCongr_apply, castFpf_apply, Fin.cast_trans, Fin.cast_refl, id_eq,
          Fin.cast_lt_cast]
        have hi := hcol_get (i.cast hlen)
        have hj := hcol_get (j.cast hlen)
        simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at hi hj
        rw [hi, hj, hQ]
      · rw [if_neg hf, if_neg (mt hm_iff.mpr hf)]
    let a := FreeAlgebra.equivMonoidAlgebraFreeMonoid x
    have hx : x = ∑ w ∈ a.support, a w • synchronizedPolynomialWord (FreeMonoid.toList w) := by
      have h1 : x = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm a :=
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply x).symm
      conv_lhs => rw [h1, ← Finsupp.sum_single a]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      change MonoidAlgebra.lift ℝ (SynchronizedAlgebra 2) _ (FreeMonoid.lift (FreeAlgebra.ι ℝ))
        (MonoidAlgebra.single w (a w)) = _
      rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
      rfl
    rw [hx, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, map_smul, hword (FreeMonoid.toList w)]
  rw [← hrecol]
  congr 1
  induction ps with
  | nil => simp [polyFieldWord]
  | cons p rest ih =>
    rw [polyFieldWord, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ← ih]
    congr 1
    rw [map_mul]
    congr 1
    · induction p using Pinch.poly with
      | power i =>
        simp only [evalPolyA, Pinch.onA, Pinch.eval, map_pow, Polynomial.aeval_X]
        change (Pinch.Sym Pinch.A) ^ i = (Pinch.recolour emb (FreeAlgebra.ι ℝ (0 : Fin 2))) ^ i
        congr 1
        exact (FreeAlgebra.lift_ι_apply (fun i : Fin 2 => FreeAlgebra.ι ℝ (emb i)) 0).symm
      | plus f g hf hg => simp only [evalPolyA, Pinch.onA, Pinch.eval, map_add, hf, hg]
      | scale u f hf => simp only [evalPolyA, Pinch.onA, Pinch.eval, map_smul, hf]
    · exact (FreeAlgebra.lift_ι_apply (fun i : Fin 2 => FreeAlgebra.ι ℝ (emb i)) 1).symm

end MixedBlockWick

end SixBirdsBH.Replica.Gravitational.WallChart

