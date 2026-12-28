import SixBirdsBH.Replica.Gravitational.WallChartNativeQ6
import SixBirdsBH.Replica.Gravitational.WallGramDual

/-!
# M4B.3 Native Markov Response, Exact 12-Cactus Cancellation, Softened-Weight Head-Uniform `H^s` Inverse, and Native Chart Bounds

Establishes the full native response and uniform invertibility layer required by M4B.3:
1. **Section 1 (Cyclic & Reversal Symmetry):** exact cyclic-shift and reversal invariance of
   `connectedBCoeff`, `nativeBCumulantDensity`, and `nativeQCumulantDensity` for all `k : ℕ`.
2. **Section 2 (Markov Semigroup `P_θ^{⊗k}` on `ChebRep`):** defines `qHermiteCoeff` and
   `markovKernelPow hl θ f` for all `θ ≥ 0`, proves `markovKernelPow hl 0 f = f`, identifies
   `markovKernelPow hl θ f` for `θ > 0` with the Mehler integral `∫ f(ys) ∏ k_{e^{-θ}}(x_i, y_i) dμ^k`,
   and constructs `ChebRep` at `R₁ < R` for both `P_θ^{⊗k} f` (uniform in `θ ≥ 0`) and
   `P_θ^{⊗k} f - f` with explicit `O(θ)` norm bound.
3. **Section 3 (Hermitian Cyclic Head Space, Exact Full-Endpoint `a_{θ,ξ}`, `b_{θ,ξ,η}`, Normalizer `N_ξ`,
   Exact Pair Identity `C_{2,[ξ]} = 1`, Coarsening Excess eq. (14a), and 4-Term `T_{full,θ}` with
   Exact `θ = 0` 12-Cactus Cancellation & `L²` Coercivity).**
4. **Section 4 (Exponential Matrix-Distance Decay, Softened-Weight Schur Conjugation, Head-Uniform
   Mixed-`H^s` Inverse `‖(P_h T_{full,θ} P_h)^{-1}‖_{H^s→H^s} ≤ 2 I_s` for all `0 ≤ θ ≤ θ_*` and all `h`).**
5. **Section 5 (Head-Independent Native Chart Constants `(A_s, B_s, V_s, r_s, L_s)` and Binomial
   Normalizer Bounds).**
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

local instance {N : ℕ} : Fintype (FpfInvolution N) := by
  unfold FpfInvolution; infer_instance

/-! ### Section 1: Cyclic and Reversal Symmetry of `connectedBCoeff`, `nativeBCumulantDensity`, and `nativeQCumulantDensity` -/

section CumulantSymmetry

/-- Reversal equivalence `Fin.rev` on `Fin N`. -/
def finRevEquiv (N : ℕ) : Fin N ≃ Fin N where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] theorem finRevEquiv_apply {N : ℕ} (x : Fin N) : finRevEquiv N x = x.rev := rfl
@[simp] theorem finRevEquiv_symm_apply {N : ℕ} (x : Fin N) : (finRevEquiv N).symm x = x.rev := rfl

theorem fpfCrossWeight_conj_rev {N c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQsymm : ∀ a b, Q a b = Q b a) (col : Fin N → Fin c)
    (f : FpfInvolution N) (hf : fpfMatches col f) :
    fpfCrossWeight Q (col ∘ Fin.rev) (conjFpf (finRevEquiv N) f) =
      fpfCrossWeight Q col f := by
  let g := conjFpf (finRevEquiv N) f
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
  rw [hprod_eq g (col ∘ Fin.rev), hprod_eq f col]
  symm
  -- Bijection `Φ : S → T`, `(a, b) ↦ ((f b).rev, (f a).rev)`
  let Φ : Fin N × Fin N → Fin N × Fin N := fun p => ((f.val p.2).rev, (f.val p.1).rev)
  refine Finset.prod_bij (fun p _ => Φ p) ?_ ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact Fin.rev_lt_rev.mpr h3
    · have hg1 : g.val (f.val p.2).rev = p.2.rev := by
        simp [g, conjFpf, f.property.1]
      rw [hg1]; exact Fin.rev_lt_rev.mpr h2
    · have hg1 : g.val (f.val p.2).rev = p.2.rev := by
        simp [g, conjFpf, f.property.1]
      have hg2 : g.val (f.val p.1).rev = p.1.rev := by
        simp [g, conjFpf, f.property.1]
      rw [hg1, hg2]; exact Fin.rev_lt_rev.mpr h1
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [Φ] at h1 h2
    have h1' : f.val p₁.2 = f.val p₂.2 := Fin.rev_inj.mp h1
    have h2' : f.val p₁.1 = f.val p₂.1 := Fin.rev_inj.mp h2
    have hp1 : p₁.1 = p₂.1 := by
      have := congrArg f.val h2'; simpa [f.property.1] using this
    have hp2 : p₁.2 = p₂.2 := by
      have := congrArg f.val h1'; simpa [f.property.1] using this
    exact Prod.ext hp1 hp2
  · intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, h3⟩
    refine ⟨((g.val q.2).rev, (g.val q.1).rev), ?_, ?_⟩
    · have hfv1 : f.val (g.val q.2).rev = q.2.rev := by
        simp [g, conjFpf, f.property.1]
      have hfv2 : f.val (g.val q.1).rev = q.1.rev := by
        simp [g, conjFpf, f.property.1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · exact Fin.rev_lt_rev.mpr h3
      · rw [hfv1]; exact Fin.rev_lt_rev.mpr h2
      · rw [hfv1, hfv2]; exact Fin.rev_lt_rev.mpr h1
    · dsimp only [Φ, g, conjFpf]
      simp [Fin.rev_rev, f.property.1]
  · intro p _
    dsimp only [Φ, Function.comp_apply]
    rw [Fin.rev_rev, Fin.rev_rev, hf p.2, hf p.1, hQsymm]

theorem fpfChordsCross_conj_rev {k : ℕ} (g : FpfInvolution k) (a b : Fin k) :
    fpfChordsCross (conjFpf (finRevEquiv k) g) a.rev b.rev ↔ fpfChordsCross g a b := by
  let h := conjFpf (finRevEquiv k) g
  have hga : h.val a.rev = (g.val a).rev := by simp [h, conjFpf]
  have hgb : h.val b.rev = (g.val b).rev := by simp [h, conjFpf]
  have hmin : ∀ x y : Fin k, min x.rev y.rev = (max x y).rev := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_right (Fin.rev_le_rev.mpr hxy)]
    · rw [max_eq_left hyx, min_eq_left (Fin.rev_le_rev.mpr hyx)]
  have hmax : ∀ x y : Fin k, max x.rev y.rev = (min x y).rev := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left (Fin.rev_le_rev.mpr hxy)]
    · rw [min_eq_right hyx, max_eq_right (Fin.rev_le_rev.mpr hyx)]
  unfold fpfChordsCross
  dsimp only
  rw [show (conjFpf (finRevEquiv k) g).val a.rev = (g.val a).rev from hga,
      show (conjFpf (finRevEquiv k) g).val b.rev = (g.val b).rev from hgb,
      hmin, hmax, hmin, hmax]
  simp only [Fin.rev_lt_rev]
  tauto

theorem fpfConnected_conj_rev {k : ℕ} (g : FpfInvolution k) :
    fpfConnected (conjFpf (finRevEquiv k) g) ↔ fpfConnected g := by
  have hadj : ∀ x y : Fin k,
      fpfAdj (conjFpf (finRevEquiv k) g) x.rev y.rev ↔ fpfAdj g x y := fun x y => by
    unfold fpfAdj
    rw [fpfChordsCross_conj_rev]
    constructor
    · rintro (heq | hcr)
      · left; exact Fin.rev_inj.mp (by simpa [conjFpf] using heq)
      · right; exact hcr
    · rintro (rfl | hcr)
      · left; simp [conjFpf]
      · right; exact hcr
  have hreach : ∀ x y : Fin k,
      fpfReach (conjFpf (finRevEquiv k) g) x.rev y.rev ↔ fpfReach g x y := by
    intro x y
    constructor
    · intro h
      have hgen : ∀ u v : Fin k, fpfReach (conjFpf (finRevEquiv k) g) u v → fpfReach g u.rev v.rev := by
        intro u v huv
        induction huv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ?_
          have hstep' : fpfAdj (conjFpf (finRevEquiv k) g) b.rev.rev c.rev.rev := by
            simpa [Fin.rev_rev] using hstep
          exact (hadj b.rev c.rev).mp hstep'
      simpa [Fin.rev_rev] using hgen x.rev y.rev h
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mpr hstep)
  unfold fpfConnected
  constructor
  · rintro ⟨hk, hall⟩
    exact ⟨hk, fun a b => (hreach a b).mp (hall a.rev b.rev)⟩
  · rintro ⟨hk, hall⟩
    exact ⟨hk, fun a b => by simpa [Fin.rev_rev] using (hreach a.rev b.rev).mpr (hall a.rev b.rev)⟩

theorem fpfChordsCross_conj_rotL {k : ℕ} (hk : 0 < k) (g : FpfInvolution k) (a b : Fin k) :
    fpfChordsCross (conjFpf (rotL k hk) g) (rotL k hk a) (rotL k hk b) ↔ fpfChordsCross g a b := by
  let σ := rotL k hk
  let h := conjFpf σ g
  have hga : h.val (σ a) = σ (g.val a) := by simp [h, conjFpf]
  have hgb : h.val (σ b) = σ (g.val b) := by simp [h, conjFpf]
  -- Helper: four distinct values `u < v < w < z` in `Fin k` remain cyclically alternating under `σ`!
  have hdir : ∀ (u v w z : Fin k), u < v → v < w → w < z →
      (min (σ u) (σ w) < min (σ v) (σ z) ∧ min (σ v) (σ z) < max (σ u) (σ w) ∧
        max (σ u) (σ w) < max (σ v) (σ z)) ∨
      (min (σ v) (σ z) < min (σ u) (σ w) ∧ min (σ u) (σ w) < max (σ v) (σ z) ∧
        max (σ v) (σ z) < max (σ u) (σ w)) := by
    intro u v w z huv hvw hwz
    have hval := rotL_val hk
    by_cases hu0 : u.val = 0
    · right
      have hv0 : v.val ≠ 0 := by have := huv; omega
      have hw0 : w.val ≠ 0 := by have := hvw; omega
      have hz0 : z.val ≠ 0 := by have := hwz; omega
      have hsu : (σ u).val = k - 1 := by simp [σ, hval, hu0]
      have hsv : (σ v).val = v.val - 1 := by simp [σ, hval, hv0]
      have hsw : (σ w).val = w.val - 1 := by simp [σ, hval, hw0]
      have hsz : (σ z).val = z.val - 1 := by simp [σ, hval, hz0]
      have hlt_vw : σ v < σ w := by change (σ v).val < (σ w).val; rw [hsv, hsw]; omega
      have hlt_wz : σ w < σ z := by change (σ w).val < (σ z).val; rw [hsw, hsz]; omega
      have hlt_zu : σ z < σ u := by change (σ z).val < (σ u).val; rw [hsz, hsu]; have := z.isLt; omega
      have hlt_wu : σ w < σ u := lt_trans hlt_wz hlt_zu
      have hlt_vz : σ v < σ z := lt_trans hlt_vw hlt_wz
      rw [min_eq_left hlt_vz.le, max_eq_right hlt_vz.le, min_eq_right hlt_wu.le, max_eq_left hlt_wu.le]
      exact ⟨hlt_vw, hlt_wz, hlt_zu⟩
    · left
      have hv0 : v.val ≠ 0 := by have := huv; omega
      have hw0 : w.val ≠ 0 := by have := hvw; omega
      have hz0 : z.val ≠ 0 := by have := hwz; omega
      have hsu : (σ u).val = u.val - 1 := by simp [σ, hval, hu0]
      have hsv : (σ v).val = v.val - 1 := by simp [σ, hval, hv0]
      have hsw : (σ w).val = w.val - 1 := by simp [σ, hval, hw0]
      have hsz : (σ z).val = z.val - 1 := by simp [σ, hval, hz0]
      have hlt_uv : σ u < σ v := by change (σ u).val < (σ v).val; rw [hsu, hsv]; omega
      have hlt_vw : σ v < σ w := by change (σ v).val < (σ w).val; rw [hsv, hsw]; omega
      have hlt_wz : σ w < σ z := by change (σ w).val < (σ z).val; rw [hsw, hsz]; omega
      have hlt_uw : σ u < σ w := lt_trans hlt_uv hlt_vw
      have hlt_vz : σ v < σ z := lt_trans hlt_vw hlt_wz
      rw [min_eq_left hlt_uw.le, max_eq_right hlt_uw.le, min_eq_left hlt_vz.le, max_eq_right hlt_vz.le]
      exact ⟨hlt_uv, hlt_vw, hlt_wz⟩
  -- Helper: `min (σ x) (σ y)` and `max (σ x) (σ y)` depend only on the unordered pair `{x, y}`
  have hpair_min : ∀ x y : Fin k, min (σ (min x y)) (σ (max x y)) = min (σ x) (σ y) := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, min_comm]
  have hpair_max : ∀ x y : Fin k, max (σ (min x y)) (σ (max x y)) = max (σ x) (σ y) := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, max_comm]
  have hf_to : ∀ (g' : FpfInvolution k) (x y : Fin k),
      fpfChordsCross g' x y → fpfChordsCross (conjFpf σ g') (σ x) (σ y) := by
    intro g' x y hcr
    unfold fpfChordsCross at hcr ⊢
    dsimp only at hcr ⊢
    rw [show (conjFpf σ g').val (σ x) = σ (g'.val x) by simp [conjFpf],
        show (conjFpf σ g').val (σ y) = σ (g'.val y) by simp [conjFpf],
        ← hpair_min x (g'.val x), ← hpair_max x (g'.val x),
        ← hpair_min y (g'.val y), ← hpair_max y (g'.val y)]
    rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hdir _ _ _ _ h1 h2 h3
    · exact (hdir _ _ _ _ h1 h2 h3).symm
  constructor
  · intro hcr
    -- Apply `hf_to` `(k - 1)` times, or simply conjugate by `σ.symm` via `rotPow`? Even simpler:
    -- `σ^k = id`, so `fpfChordsCross` under `σ` implies under `σ^k = id` by `k - 1` applications!
    have hiter : ∀ m : ℕ, fpfChordsCross (conjFpf (rotPow k hk m) (conjFpf σ g))
        (rotPow k hk m (σ a)) (rotPow k hk m (σ b)) := by
      intro m
      induction m with
      | zero => simpa [rotPow_zero, conjFpf] using hcr
      | succ n ihn =>
        have hstep := hf_to (conjFpf (rotPow k hk n) (conjFpf σ g))
          (rotPow k hk n (σ a)) (rotPow k hk n (σ b)) ihn
        have hcomp : conjFpf σ (conjFpf (rotPow k hk n) (conjFpf σ g)) =
            conjFpf (rotPow k hk (n + 1)) (conjFpf σ g) := by
          apply Subtype.ext; funext x; simp [conjFpf, rotPow_succ, σ]
        rw [hcomp] at hstep
        simpa [rotPow_succ, σ] using hstep
    have hkm1 := hiter (k - 1)
    have hpow_id : ∀ x : Fin k, rotPow k hk (k - 1) (σ x) = x := fun x => by
      have h1 : rotPow k hk (k - 1) (σ x) = rotPow k hk k x := by
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have hcomm : ∀ n : ℕ, rotPow k hk n (σ x) = σ (rotPow k hk n x) := by
          intro n; induction n with
          | zero => rfl
          | succ m ihm => simp [rotPow_succ, σ, ihm]
        calc rotPow k hk (k - 1) (σ x)
            = σ (rotPow k hk (k - 1) x) := hcomm (k - 1)
          _ = rotPow k hk (k - 1 + 1) x := by simp [rotPow_succ, σ]
          _ = rotPow k hk k x := by rw [hk1]
      rw [h1]
      apply Fin.ext
      rw [rotPow_val hk k le_rfl x, if_pos x.isLt, Nat.sub_self, zero_add]
    have hinv_eq : conjFpf (rotPow k hk (k - 1)) (conjFpf σ g) = g := by
      apply Subtype.ext; funext x
      simp only [conjFpf_apply]
      have hsymm : σ.symm ((rotPow k hk (k - 1)).symm x) = x := by
        have h1 := hpow_id (σ.symm ((rotPow k hk (k - 1)).symm x))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
        exact h1.symm
      rw [hsymm, hpow_id]
    rw [hinv_eq, hpow_id, hpow_id] at hkm1
    exact hkm1
  · exact hf_to g a b

theorem fpfConnected_conj_rotL {k : ℕ} (hk : 0 < k) (g : FpfInvolution k) :
    fpfConnected (conjFpf (rotL k hk) g) ↔ fpfConnected g := by
  let σ := rotL k hk
  have hadj : ∀ x y : Fin k, fpfAdj (conjFpf σ g) (σ x) (σ y) ↔ fpfAdj g x y := fun x y => by
    unfold fpfAdj
    rw [fpfChordsCross_conj_rotL hk g x y]
    constructor
    · rintro (heq | hcr)
      · left; exact σ.injective (by simpa [conjFpf] using heq)
      · right; exact hcr
    · rintro (rfl | hcr)
      · left; simp [conjFpf]
      · right; exact hcr
  have hreach : ∀ x y : Fin k, fpfReach (conjFpf σ g) (σ x) (σ y) ↔ fpfReach g x y := by
    intro x y
    constructor
    · intro h
      have hgen : ∀ u v : Fin k, fpfReach (conjFpf σ g) u v → fpfReach g (σ.symm u) (σ.symm v) := by
        intro u v huv
        induction huv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ?_
          have hstep' : fpfAdj (conjFpf σ g) (σ (σ.symm b)) (σ (σ.symm c)) := by
            simpa using hstep
          exact (hadj (σ.symm b) (σ.symm c)).mp hstep'
      simpa using hgen (σ x) (σ y) h
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mpr hstep)
  unfold fpfConnected
  constructor
  · rintro ⟨_, hall⟩
    exact ⟨hk, fun a b => (hreach a b).mp (hall (σ a) (σ b))⟩
  · rintro ⟨_, hall⟩
    exact ⟨hk, fun a b => by simpa using (hreach (σ.symm a) (σ.symm b)).mpr (hall (σ.symm a) (σ.symm b))⟩

private theorem conjFpf_trans_finCongr {n m : ℕ} (h : n = m) (e : Fin n ≃ Fin n)
    (g : FpfInvolution n) :
    conjFpf (e.trans (finCongr h)) g = castFpf h (conjFpf e g) := by
  subst h; rfl

/-- Moving a single leading `B`-letter `Sum.inr ()` to the tail of ANY mixed word `ws` preserves
`fpfMixedWickSumB q _ fpfConnected`! -/
theorem fpfMixedWickSumB_inr_append_eq_append_inr (q : ℝ) (ws : List (ℕ ⊕ Unit)) :
    fpfMixedWickSumB q (Sum.inr () :: ws) (fun h => fpfConnected h) =
      fpfMixedWickSumB q (ws ++ [Sum.inr ()]) (fun h => fpfConnected h) := by
  classical
  let w₁ : List (ℕ ⊕ Unit) := Sum.inr () :: ws
  let w₂ : List (ℕ ⊕ Unit) := ws ++ [Sum.inr ()]
  have hlen1 : mixedLen w₁ = 1 + mixedLen ws := rfl
  have hlen2 : mixedLen w₂ = mixedLen ws + 1 := by simp [w₂, mixedLen_append, mixedLen]
  have hlen_eq : mixedLen w₁ = mixedLen w₂ := by omega
  have hNpos : 0 < mixedLen w₁ := by omega
  have hbc1 : bCount w₁ = 1 + bCount ws := by
    have hs : w₁ = [Sum.inr ()] ++ ws := rfl
    rw [hs, bCount_append, bCount_inr]
  have hbc2 : bCount w₂ = bCount ws + 1 := by
    rw [bCount_append, bCount_inr]
  have hbc_eq : bCount w₁ = bCount w₂ := by omega
  have hbc_pos : 0 < bCount w₁ := by omega
  let σ : Fin (mixedLen w₁) ≃ Fin (mixedLen w₂) :=
    (rotL (mixedLen w₁) hNpos).trans (finCongr hlen_eq)
  have hσ_val : ∀ x : Fin (mixedLen w₁),
      (σ x).val = if x.val = 0 then mixedLen ws else x.val - 1 := fun x => by
    change (rotL (mixedLen w₁) hNpos x).val = _
    rw [rotL_val hNpos x]
    have : mixedLen w₁ - 1 = mixedLen ws := by omega
    rw [this]
  have hσs_val : ∀ y : Fin (mixedLen w₂),
      (σ.symm y).val = if y.val = mixedLen ws then 0 else y.val + 1 := fun y => by
    have h := hσ_val (σ.symm y)
    rw [Equiv.apply_symm_apply] at h
    have hy := y.isLt; have hx := (σ.symm y).isLt
    split_ifs at h ⊢ <;> omega
  have hcol_σ : ∀ x : Fin (mixedLen w₁), mixedColor w₂ (σ x) = mixedColor w₁ x := by
    intro x
    by_cases hx0 : x.val = 0
    · have h1c : mixedColor w₁ x = 1 := by
        change (if h : x.val < 1 then (1 : Fin 2) else _) = 1
        rw [dif_pos (by omega)]
      have hge : mixedLen ws ≤ (σ x).val := by rw [hσ_val, if_pos hx0]
      have h2c : mixedColor w₂ (σ x) = 1 := by
        rw [mixedColor_append_right ws [Sum.inr ()] (σ x) hge]
        change (if h : (σ x).val - mixedLen ws < 1 then (1 : Fin 2) else _) = 1
        rw [dif_pos (by rw [hσ_val, if_pos hx0]; omega)]
      rw [h1c, h2c]
    · have h1c : mixedColor w₁ x = mixedColor ws ⟨x.val - 1, by have := x.isLt; omega⟩ := by
        change (if h : x.val < 1 then (1 : Fin 2) else mixedColor ws ⟨x.val - 1, _⟩) = _
        rw [dif_neg (by omega)]
      have hlt : (σ x).val < mixedLen ws := by rw [hσ_val, if_neg hx0]; have := x.isLt; omega
      have h2c : mixedColor w₂ (σ x) = mixedColor ws ⟨(σ x).val, hlt⟩ :=
        mixedColor_append_left ws [Sum.inr ()] (σ x) hlt
      rw [h1c, h2c]; congr 1; apply Fin.ext; rw [hσ_val, if_neg hx0]
  have hslot_σ : ∀ x₁ x₂ : Fin (mixedLen w₁),
      mixedSlotOf w₂ (σ x₁).val = mixedSlotOf w₂ (σ x₂).val ↔
        mixedSlotOf w₁ x₁.val = mixedSlotOf w₁ x₂.val := by
    intro x₁ x₂
    have hslot1 : ∀ x : Fin (mixedLen w₁),
        mixedSlotOf w₁ x.val = if x.val = 0 then 0 else 1 + mixedSlotOf ws (x.val - 1) := fun x => by
      by_cases hx0 : x.val = 0
      · rw [if_pos hx0, hx0]; simp [w₁, mixedSlotOf]
      · rw [if_neg hx0]; simp [w₁, mixedSlotOf, Nat.not_lt.mpr (Nat.one_le_iff_ne_zero.mpr hx0)]
    have hslot2 : ∀ x : Fin (mixedLen w₁),
        mixedSlotOf w₂ (σ x).val = if x.val = 0 then ws.length else mixedSlotOf ws (x.val - 1) := fun x => by
      by_cases hx0 : x.val = 0
      · rw [if_pos hx0]
        have hEq : (σ x).val = mixedLen ws + 0 := by rw [hσ_val, if_pos hx0, add_zero]
        rw [hEq, mixedSlotOf_append_right ws [Sum.inr ()] 0]
        simp [mixedSlotOf]
      · rw [if_neg hx0]
        have hlt : (σ x).val < mixedLen ws := by rw [hσ_val, if_neg hx0]; have := x.isLt; omega
        rw [mixedSlotOf_append_left ws [Sum.inr ()] hlt, hσ_val, if_neg hx0]
    have hlt_ws : ∀ (l : List (ℕ ⊕ Unit)) (n : ℕ), n < mixedLen l → mixedSlotOf l n < l.length := by
      intro l
      induction l with
      | nil => intro n hn; simp [mixedLen] at hn
      | cons a tl ih =>
        intro n hn
        cases a with
        | inl m =>
          simp only [mixedLen] at hn
          unfold mixedSlotOf
          split_ifs with hlt
          · exact Nat.succ_pos _
          · have hih := ih (n - m) (by omega); simp only [List.length_cons]; omega
        | inr _ =>
          simp only [mixedLen] at hn
          unfold mixedSlotOf
          split_ifs with hlt
          · exact Nat.succ_pos _
          · have hih := ih (n - 1) (by omega); simp only [List.length_cons]; omega
    rw [hslot1 x₁, hslot1 x₂, hslot2 x₁, hslot2 x₂]
    by_cases h1 : x₁.val = 0 <;> by_cases h2 : x₂.val = 0
    · simp [h1, h2]
    · have hl2 : mixedSlotOf ws (x₂.val - 1) < ws.length := hlt_ws ws _ (by have := x₂.isLt; omega)
      simp only [h1, h2, ↓reduceIte]; omega
    · have hl1 : mixedSlotOf ws (x₁.val - 1) < ws.length := hlt_ws ws _ (by have := x₁.isLt; omega)
      simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
  -- Induced bijection on `B`-indices `τ : Fin (bCount w₁) ≃ Fin (bCount w₂)` is `(rotL (bCount w₁) hbc_pos).trans (finCongr hbc_eq)`!
  let τ : Fin (bCount w₁) ≃ Fin (bCount w₂) := (rotL (bCount w₁) hbc_pos).trans (finCongr hbc_eq)
  have hσ_emb : ∀ i : Fin (bCount w₁), σ (bPosEmb w₁ i) = bPosEmb w₂ (τ i) := by
    -- Both `σ ∘ bPosEmb w₁ ∘ τ.symm` and `bPosEmb w₂` are strictly increasing bijections from `Fin (bCount w₂)` to `bPosSet w₂`!
    have hset_eq : Finset.univ.image (fun j : Fin (bCount w₂) => σ (bPosEmb w₁ (τ.symm j))) = bPosSet w₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, bPosSet, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        rw [hcol_σ]; exact bPosEmb_color w₁ _
      · intro hy
        have hx : mixedColor w₁ (σ.symm y) = 1 := by
          have := hcol_σ (σ.symm y); rw [Equiv.apply_symm_apply] at this; exact this.symm.trans hy
        obtain ⟨i, hi⟩ := (mem_range_bPosEmb_iff w₁ (σ.symm y)).mpr hx
        exact ⟨τ i, by rw [Equiv.symm_apply_apply, hi, Equiv.apply_symm_apply]⟩
    have hmono : StrictMono (fun j : Fin (bCount w₂) => σ (bPosEmb w₁ (τ.symm j))) := by
      intro j₁ j₂ hlt
      -- Notice `bPosEmb w₁ 0 = 0` since `mixedColor w₁ 0 = 1`!
      have hb0_mem : (⟨0, hNpos⟩ : Fin (mixedLen w₁)) ∈ bPosSet w₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (if h : (0 : ℕ) < 1 then (1 : Fin 2) else _) = 1; rw [dif_pos (by omega)]
      have hb0_eq : bPosEmb w₁ ⟨0, hbc_pos⟩ = ⟨0, hNpos⟩ := by
        obtain ⟨i₀, hi₀⟩ := (mem_range_bPosEmb_iff w₁ ⟨0, hNpos⟩).mpr (Finset.mem_filter.mp hb0_mem).2
        by_contra hne
        have hpos : (0 : ℕ) < (bPosEmb w₁ ⟨0, hbc_pos⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have hle : (⟨0, hbc_pos⟩ : Fin (bCount w₁)) ≤ i₀ := Nat.zero_le i₀.val
        have := (bPosEmb w₁).monotone hle
        rw [hi₀] at this
        exact absurd this (not_le.mpr (Fin.mk_lt_mk.mpr hpos))
      have hτs_val : ∀ j : Fin (bCount w₂),
          (τ.symm j).val = if j.val + 1 = bCount w₁ then 0 else j.val + 1 := fun j => by
        change ((rotL (bCount w₁) hbc_pos).symm (j.cast hbc_eq.symm)).val = _
        rw [rotL_symm_val hbc_pos]; rfl
      have hj1_lt : j₁.val + 1 < bCount w₁ := by have := j₂.isLt; omega
      have hi1_pos : (τ.symm j₁).val ≠ 0 := by rw [hτs_val, if_neg (by omega)]; omega
      have hx1_pos : (bPosEmb w₁ (τ.symm j₁)).val ≠ 0 := by
        intro h0
        have heq : bPosEmb w₁ (τ.symm j₁) = bPosEmb w₁ ⟨0, hbc_pos⟩ := by rw [hb0_eq]; exact Fin.ext h0
        exact hi1_pos (congrArg Fin.val ((bPosEmb w₁).injective heq))
      by_cases hj2_last : j₂.val + 1 = bCount w₁
      · have hi2_0 : τ.symm j₂ = ⟨0, hbc_pos⟩ := Fin.ext (by rw [hτs_val, if_pos hj2_last])
        change (σ (bPosEmb w₁ (τ.symm j₁))).val < (σ (bPosEmb w₁ (τ.symm j₂))).val
        rw [hi2_0, hb0_eq, hσ_val, if_neg hx1_pos, hσ_val, if_pos rfl]
        have := (bPosEmb w₁ (τ.symm j₁)).isLt; omega
      · have hi2_pos : (τ.symm j₂).val ≠ 0 := by rw [hτs_val, if_neg hj2_last]; omega
        have hx2_pos : (bPosEmb w₁ (τ.symm j₂)).val ≠ 0 := by
          intro h0
          have heq : bPosEmb w₁ (τ.symm j₂) = bPosEmb w₁ ⟨0, hbc_pos⟩ := by rw [hb0_eq]; exact Fin.ext h0
          exact hi2_pos (congrArg Fin.val ((bPosEmb w₁).injective heq))
        have hi_lt : τ.symm j₁ < τ.symm j₂ := by
          change (τ.symm j₁).val < (τ.symm j₂).val
          rw [hτs_val, if_neg (by omega), hτs_val, if_neg hj2_last]
          exact Nat.add_lt_add_right hlt 1
        have hx_lt := (bPosEmb w₁).strictMono hi_lt
        change (σ (bPosEmb w₁ (τ.symm j₁))).val < (σ (bPosEmb w₁ (τ.symm j₂))).val
        rw [hσ_val, if_neg hx1_pos, hσ_val, if_neg hx2_pos]
        omega
    -- Any two strictly increasing maps `Fin m → Fin n` with the same image are equal!
    have heq_fn : (fun j : Fin (bCount w₂) => σ (bPosEmb w₁ (τ.symm j))) = fun j => bPosEmb w₂ j := by
      let f1 : Fin (bCount w₂) ↪o Fin (mixedLen w₂) := OrderEmbedding.ofStrictMono _ hmono
      have hmem1 : ∀ j : Fin (bCount w₂), f1 j ∈ bPosSet w₂ := fun j => by
        rw [← hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact Finset.orderEmbOfFin_unique (s := bPosSet w₂) rfl hmem1 f1.strictMono
    intro i
    have h := congrFun heq_fn (τ i)
    simpa using h
  -- Now compare `fpfMixedWickSumB` via `conjFpfEquiv σ`!
  unfold fpfMixedWickSumB
  refine Fintype.sum_equiv (conjFpfEquiv σ) _ _ fun f => ?_
  have hm_iff : fpfMatches (mixedColor w₂) (conjFpf σ f) ↔ fpfMatches (mixedColor w₁) f := by
    constructor
    · intro h2 x
      have h := h2 (σ x)
      simp only [conjFpf_apply, Equiv.symm_apply_apply] at h
      rw [hcol_σ, hcol_σ] at h
      exact h
    · intro h1 y
      have h := h1 (σ.symm y)
      simp only [conjFpf_apply]
      rw [hcol_σ, h, ← hcol_σ (σ.symm y), Equiv.apply_symm_apply]
  change (if hf : fpfMatches (mixedColor w₁) f then _ else 0) =
    if hf : fpfMatches (mixedColor w₂) (conjFpf σ f) then _ else 0
  by_cases hf : fpfMatches (mixedColor w₁) f
  · have hf2 : fpfMatches (mixedColor w₂) (conjFpf σ f) := hm_iff.mpr hf
    rw [dif_pos hf, dif_pos hf2]
    have hni_iff : noIntraMixed w₂ (conjFpf σ f) ↔ noIntraMixed w₁ f := by
      constructor
      · intro h2 x hEq
        exact h2 (σ x) (by
          have h1 := (hslot_σ (f.val x) x).mpr hEq
          simpa [conjFpf] using h1)
      · intro h1 y hEq
        have hEq' : mixedSlotOf w₂ (σ (f.val (σ.symm y))).val = mixedSlotOf w₂ (σ (σ.symm y)).val := by
          simpa [conjFpf] using hEq
        exact h1 (σ.symm y) ((hslot_σ (f.val (σ.symm y)) (σ.symm y)).mp hEq')
    have hrest : bRestriction w₂ (conjFpf σ f) hf2 = conjFpf τ (bRestriction w₁ f hf) := by
      apply Subtype.ext; funext j
      apply (bPosEmb w₂).injective
      rw [bPosEmb_bRestriction]
      have h1 : bPosEmb w₂ j = σ (bPosEmb w₁ (τ.symm j)) := by simpa using (hσ_emb (τ.symm j)).symm
      rw [h1, conjFpf_apply, Equiv.symm_apply_apply, conjFpf_apply, ← hσ_emb, bPosEmb_bRestriction]
    have hconn_iff : fpfConnected (bRestriction w₂ (conjFpf σ f) hf2) ↔ fpfConnected (bRestriction w₁ f hf) := by
      rw [hrest, conjFpf_trans_finCongr hbc_eq (rotL (bCount w₁) hbc_pos)]
      have hcast_conn : ∀ {n m : ℕ} (hnm : n = m) (g : FpfInvolution n),
          fpfConnected (castFpf hnm g) ↔ fpfConnected g := by
        intro n m hnm g; subst hnm; rfl
      rw [hcast_conn, fpfConnected_conj_rotL hbc_pos]
    have hcr : fpfCrossWeight (nativeQ q) (mixedColor w₂) (conjFpf σ f) =
        fpfCrossWeight (nativeQ q) (mixedColor w₁) f := by
      have hrot := fpfCrossWeight_conj_rotL hNpos (nativeQ q) (nativeQ_symm q) (mixedColor w₁) f hf
      rw [← hrot]
      -- `conjFpf σ f` is `castFpf hlen_eq (conjFpf (rotL ...) f)`
      unfold fpfCrossWeight
      refine Fintype.prod_equiv (finCongr hlen_eq).symm _ _ fun i =>
        Fintype.prod_equiv (finCongr hlen_eq).symm _ _ fun j => ?_
      have hcol_eq : ∀ u : Fin (mixedLen w₂),
          mixedColor w₂ u = (mixedColor w₁ ∘ (rotL (mixedLen w₁) hNpos).symm) ((finCongr hlen_eq).symm u) := fun u => by
        have := hcol_σ (σ.symm u); rw [Equiv.apply_symm_apply] at this; exact this
      have hval_eq : ∀ u : Fin (mixedLen w₂),
          ((conjFpf σ f).val u).val =
            ((conjFpf (rotL (mixedLen w₁) hNpos) f).val ((finCongr hlen_eq).symm u)).val := fun u => by
        simp [σ, conjFpf]
      have hlt_iff : (i < j ∧ j < (conjFpf σ f).val i ∧ (conjFpf σ f).val i < (conjFpf σ f).val j) ↔
          ((finCongr hlen_eq).symm i < (finCongr hlen_eq).symm j ∧
            (finCongr hlen_eq).symm j < (conjFpf (rotL (mixedLen w₁) hNpos) f).val ((finCongr hlen_eq).symm i) ∧
            (conjFpf (rotL (mixedLen w₁) hNpos) f).val ((finCongr hlen_eq).symm i) <
              (conjFpf (rotL (mixedLen w₁) hNpos) f).val ((finCongr hlen_eq).symm j)) := by
        simp only [Fin.lt_def, hval_eq]; rfl
      rw [hcol_eq i, hcol_eq j]
      exact if_congr hlt_iff rfl rfl
    change (if noIntraMixed w₁ f ∧ fpfConnected (bRestriction w₁ f hf) then
        fpfCrossWeight (nativeQ q) (mixedColor w₁) f else 0) =
      if noIntraMixed w₂ (conjFpf σ f) ∧ fpfConnected (bRestriction w₂ (conjFpf σ f) hf2) then
        fpfCrossWeight (nativeQ q) (mixedColor w₂) (conjFpf σ f) else 0
    rw [hcr]
    by_cases hc : noIntraMixed w₁ f ∧ fpfConnected (bRestriction w₁ f hf)
    · rw [if_pos hc, if_pos ⟨hni_iff.mpr hc.1, hconn_iff.mpr hc.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨hni_iff.mp h.1, hconn_iff.mp h.2⟩)]
  · rw [dif_neg hf, dif_neg (mt hm_iff.mp hf)]

/-- Reversing ANY mixed word `ws` preserves `fpfMixedWickSumB q _ fpfConnected`! -/
theorem fpfMixedWickSumB_reverse_eq (q : ℝ) (ws : List (ℕ ⊕ Unit)) :
    fpfMixedWickSumB q ws.reverse (fun h => fpfConnected h) =
      fpfMixedWickSumB q ws (fun h => fpfConnected h) := by
  classical
  have hlen_rev : ∀ l : List (ℕ ⊕ Unit), mixedLen l.reverse = mixedLen l := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      rw [List.reverse_cons, mixedLen_append, ih]
      cases a <;> simp [mixedLen] <;> omega
  have hbc_rev : ∀ l : List (ℕ ⊕ Unit), bCount l.reverse = bCount l := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      rw [List.reverse_cons, bCount_append, ih]
      cases a with
      | inl m =>
        have : Sum.inl m :: tl = [Sum.inl m] ++ tl := rfl
        rw [this, bCount_append, bCount_inl, zero_add, add_zero]
      | inr u =>
        have : Sum.inr u :: tl = [Sum.inr u] ++ tl := rfl
        rw [this, bCount_append, bCount_inr, add_comm]
  have hcol_rev : ∀ (l : List (ℕ ⊕ Unit)) (x : Fin (mixedLen l)),
      mixedColor l.reverse (x.rev.cast (hlen_rev l).symm) = mixedColor l x := by
    have hmc_congr : ∀ {l₁ l₂ : List (ℕ ⊕ Unit)} (h : l₁ = l₂) (y : Fin (mixedLen l₁)),
        mixedColor l₁ y = mixedColor l₂ (y.cast (congrArg mixedLen h)) := by
      intro l₁ l₂ h y; subst h; rfl
    intro l
    induction l with
    | nil => intro x; exact Fin.elim0 x
    | cons a tl ih =>
      intro x
      cases a with
      | inl m =>
        have hx_rev_val : (x.rev.cast (hlen_rev (Sum.inl m :: tl)).symm).val = mixedLen tl + m - 1 - x.val := by
          simp only [Fin.val_cast, Fin.val_rev, mixedLen]; omega
        rw [hmc_congr (List.reverse_cons)]
        by_cases hxm : x.val < m
        · have h1 : mixedColor (Sum.inl m :: tl) x = 0 := by
            change (if h : x.val < m then (0 : Fin 2) else _) = 0; rw [dif_pos hxm]
          have hge : mixedLen tl.reverse ≤ ((x.rev.cast (hlen_rev (Sum.inl m :: tl)).symm).cast (congrArg mixedLen List.reverse_cons)).val := by
            simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega
          rw [h1, mixedColor_append_right tl.reverse [Sum.inl m] _ hge]
          change (if h : _ < m then (0 : Fin 2) else _) = 0
          rw [dif_pos (by simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega)]
        · have hxl : x.val < m + mixedLen tl := x.isLt
          have h1 : mixedColor (Sum.inl m :: tl) x = mixedColor tl ⟨x.val - m, by omega⟩ := by
            change (if h : x.val < m then (0 : Fin 2) else mixedColor tl _) = _; rw [dif_neg hxm]
          have hlt : ((x.rev.cast (hlen_rev (Sum.inl m :: tl)).symm).cast (congrArg mixedLen List.reverse_cons)).val < mixedLen tl.reverse := by
            simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega
          rw [h1, mixedColor_append_left tl.reverse [Sum.inl m] _ hlt]
          have hsub := ih ⟨x.val - m, by omega⟩
          rw [← hsub]; congr 1; apply Fin.ext
          simp only [Fin.val_cast, Fin.val_rev]
          have := hx_rev_val; simp only [Fin.val_cast, Fin.val_rev] at this; omega
      | inr _ =>
        have hx_rev_val : (x.rev.cast (hlen_rev (Sum.inr () :: tl)).symm).val = mixedLen tl - x.val := by
          simp only [Fin.val_cast, Fin.val_rev]
          change mixedLen (Sum.inr () :: tl) - (x.val + 1) = _
          simp only [mixedLen]; omega
        rw [hmc_congr (List.reverse_cons)]
        by_cases hx0 : x.val = 0
        · have h1 : mixedColor (Sum.inr () :: tl) x = 1 := by
            change (if h : x.val < 1 then (1 : Fin 2) else _) = 1; rw [dif_pos (by omega)]
          have hge : mixedLen tl.reverse ≤ ((x.rev.cast (hlen_rev (Sum.inr () :: tl)).symm).cast (congrArg mixedLen List.reverse_cons)).val := by
            simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega
          rw [h1, mixedColor_append_right tl.reverse [Sum.inr ()] _ hge]
          change (if h : _ < 1 then (1 : Fin 2) else _) = 1
          rw [dif_pos (by simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega)]
        · have hxl : x.val < 1 + mixedLen tl := x.isLt
          have h1 : mixedColor (Sum.inr () :: tl) x = mixedColor tl ⟨x.val - 1, by omega⟩ := by
            change (if h : x.val < 1 then (1 : Fin 2) else mixedColor tl _) = _; rw [dif_neg (by omega)]
          have hlt : ((x.rev.cast (hlen_rev (Sum.inr () :: tl)).symm).cast (congrArg mixedLen List.reverse_cons)).val < mixedLen tl.reverse := by
            simp only [Fin.val_cast]; rw [hlen_rev]; have := hx_rev_val; simp only [Fin.val_cast] at this; omega
          rw [h1, mixedColor_append_left tl.reverse [Sum.inr ()] _ hlt]
          have hsub := ih ⟨x.val - 1, by omega⟩
          rw [← hsub]; congr 1; apply Fin.ext
          simp only [Fin.val_cast, Fin.val_rev]
          have := hx_rev_val; simp only [Fin.val_cast, Fin.val_rev] at this; omega
  have hslot_rev : ∀ (l : List (ℕ ⊕ Unit)) (x : Fin (mixedLen l)),
      mixedSlotOf l.reverse (x.rev.cast (hlen_rev l).symm).val + 1 + mixedSlotOf l x.val = l.length := by
    intro l
    induction l with
    | nil => intro x; exact Fin.elim0 x
    | cons a tl ih =>
      intro x
      cases a with
      | inl m =>
        have hxl : x.val < m + mixedLen tl := x.isLt
        have hx_rev_val : (x.rev.cast (hlen_rev (Sum.inl m :: tl)).symm).val = mixedLen tl + m - 1 - x.val := by
          simp only [Fin.val_cast, Fin.val_rev, mixedLen]; omega
        rw [hx_rev_val]
        by_cases hxm : x.val < m
        · have hs1 : mixedSlotOf (Sum.inl m :: tl) x.val = 0 := by simp [mixedSlotOf, hxm]
          have hsplit : mixedLen tl + m - 1 - x.val = mixedLen tl.reverse + (m - 1 - x.val) := by rw [hlen_rev]; omega
          rw [List.reverse_cons, hsplit, mixedSlotOf_append_right tl.reverse [Sum.inl m], hs1]
          have hs2 : mixedSlotOf [Sum.inl m] (m - 1 - x.val) = 0 := by simp [mixedSlotOf]; omega
          rw [hs2, List.length_reverse]; simp
        · have hs1 : mixedSlotOf (Sum.inl m :: tl) x.val = 1 + mixedSlotOf tl (x.val - m) := by
            simp [mixedSlotOf, hxm]
          have hlt : mixedLen tl + m - 1 - x.val < mixedLen tl.reverse := by rw [hlen_rev]; omega
          rw [List.reverse_cons, mixedSlotOf_append_left tl.reverse [Sum.inl m] hlt, hs1]
          have hsub := ih ⟨x.val - m, by omega⟩
          have hval_eq : mixedLen tl + m - 1 - x.val =
              ((⟨x.val - m, by omega⟩ : Fin (mixedLen tl)).rev.cast (hlen_rev tl).symm).val := by
            simp only [Fin.val_cast, Fin.val_rev]; omega
          rw [hval_eq]; dsimp only at hsub; simp only [List.length_cons]; omega
      | inr _ =>
        have hxl : x.val < 1 + mixedLen tl := x.isLt
        have hx_rev_val : (x.rev.cast (hlen_rev (Sum.inr () :: tl)).symm).val = mixedLen tl - x.val := by
          simp only [Fin.val_cast, Fin.val_rev]
          change mixedLen (Sum.inr () :: tl) - (x.val + 1) = _
          simp only [mixedLen]; omega
        rw [hx_rev_val]
        by_cases hx0 : x.val = 0
        · have hs1 : mixedSlotOf (Sum.inr () :: tl) x.val = 0 := by simp [mixedSlotOf, hx0]
          have hsplit : mixedLen tl - x.val = mixedLen tl.reverse + 0 := by rw [hlen_rev, hx0]; omega
          rw [List.reverse_cons, hsplit, mixedSlotOf_append_right tl.reverse [Sum.inr ()] 0, hs1]
          simp [mixedSlotOf, List.length_reverse]
        · have hs1 : mixedSlotOf (Sum.inr () :: tl) x.val = 1 + mixedSlotOf tl (x.val - 1) := by
            simp [mixedSlotOf, Nat.not_lt.mpr (Nat.one_le_iff_ne_zero.mpr hx0)]
          have hlt : mixedLen tl - x.val < mixedLen tl.reverse := by rw [hlen_rev]; omega
          rw [List.reverse_cons, mixedSlotOf_append_left tl.reverse [Sum.inr ()] hlt, hs1]
          have hsub := ih ⟨x.val - 1, by omega⟩
          have hval_eq : mixedLen tl - x.val =
              ((⟨x.val - 1, by omega⟩ : Fin (mixedLen tl)).rev.cast (hlen_rev tl).symm).val := by
            simp only [Fin.val_cast, Fin.val_rev]; omega
          rw [hval_eq]; dsimp only at hsub; simp only [List.length_cons]; omega
  let hlen := hlen_rev ws
  let hbc := hbc_rev ws
  let σ : Fin (mixedLen ws) ≃ Fin (mixedLen ws.reverse) :=
    (finRevEquiv (mixedLen ws)).trans (finCongr hlen.symm)
  let τ : Fin (bCount ws) ≃ Fin (bCount ws.reverse) :=
    (finRevEquiv (bCount ws)).trans (finCongr hbc.symm)
  have hcol_σ : ∀ x : Fin (mixedLen ws), mixedColor ws.reverse (σ x) = mixedColor ws x := hcol_rev ws
  have hσ_emb : ∀ i : Fin (bCount ws), σ (bPosEmb ws i) = bPosEmb ws.reverse (τ i) := by
    have hset_eq : Finset.univ.image (fun j : Fin (bCount ws.reverse) => σ (bPosEmb ws (τ.symm j))) = bPosSet ws.reverse := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, bPosSet, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; rw [hcol_σ]; exact bPosEmb_color ws _
      · intro hy
        have hx : mixedColor ws (σ.symm y) = 1 := by
          have := hcol_σ (σ.symm y); rw [Equiv.apply_symm_apply] at this; exact this.symm.trans hy
        obtain ⟨i, hi⟩ := (mem_range_bPosEmb_iff ws (σ.symm y)).mpr hx
        exact ⟨τ i, by rw [Equiv.symm_apply_apply, hi, Equiv.apply_symm_apply]⟩
    have hmono : StrictMono (fun j : Fin (bCount ws.reverse) => σ (bPosEmb ws (τ.symm j))) := by
      intro j₁ j₂ hlt
      have h1 : τ.symm j₂ < τ.symm j₁ := by
        change (j₂.cast hbc).rev < (j₁.cast hbc).rev
        exact Fin.rev_lt_rev.mpr (show (j₁.cast hbc).val < (j₂.cast hbc).val from hlt)
      have h2 := (bPosEmb ws).strictMono h1
      change (bPosEmb ws (τ.symm j₁)).rev.cast hlen.symm < (bPosEmb ws (τ.symm j₂)).rev.cast hlen.symm
      exact show ((bPosEmb ws (τ.symm j₁)).rev).val < ((bPosEmb ws (τ.symm j₂)).rev).val from Fin.rev_lt_rev.mpr h2
    have heq_fn : (fun j : Fin (bCount ws.reverse) => σ (bPosEmb ws (τ.symm j))) = fun j => bPosEmb ws.reverse j := by
      let f1 : Fin (bCount ws.reverse) ↪o Fin (mixedLen ws.reverse) := OrderEmbedding.ofStrictMono _ hmono
      have hmem1 : ∀ j : Fin (bCount ws.reverse), f1 j ∈ bPosSet ws.reverse := fun j => by
        rw [← hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      exact Finset.orderEmbOfFin_unique (s := bPosSet ws.reverse) rfl hmem1 f1.strictMono
    intro i; simpa using congrFun heq_fn (τ i)
  symm
  unfold fpfMixedWickSumB
  refine Fintype.sum_equiv (conjFpfEquiv σ) _ _ fun f => ?_
  have hm_iff : fpfMatches (mixedColor ws.reverse) (conjFpf σ f) ↔ fpfMatches (mixedColor ws) f := by
    constructor
    · intro h2 x
      have h := h2 (σ x)
      simp only [conjFpf_apply, Equiv.symm_apply_apply] at h
      rw [hcol_σ, hcol_σ] at h
      exact h
    · intro h1 y
      have h := h1 (σ.symm y)
      simp only [conjFpf_apply]
      rw [hcol_σ, h, ← hcol_σ (σ.symm y), Equiv.apply_symm_apply]
  change (if hf : fpfMatches (mixedColor ws) f then _ else 0) =
    if hf : fpfMatches (mixedColor ws.reverse) (conjFpf σ f) then _ else 0
  by_cases hf : fpfMatches (mixedColor ws) f
  · have hf2 : fpfMatches (mixedColor ws.reverse) (conjFpf σ f) := hm_iff.mpr hf
    rw [dif_pos hf, dif_pos hf2]
    have hslot_σ : ∀ x₁ x₂ : Fin (mixedLen ws),
        mixedSlotOf ws.reverse (σ x₁).val = mixedSlotOf ws.reverse (σ x₂).val ↔
          mixedSlotOf ws x₁.val = mixedSlotOf ws x₂.val := fun x₁ x₂ => by
      have h1 := hslot_rev ws x₁; have h2 := hslot_rev ws x₂
      change mixedSlotOf ws.reverse (x₁.rev.cast hlen.symm).val = mixedSlotOf ws.reverse (x₂.rev.cast hlen.symm).val ↔ _
      omega
    have hni_iff : noIntraMixed ws.reverse (conjFpf σ f) ↔ noIntraMixed ws f := by
      constructor
      · intro h2 x hEq
        exact h2 (σ x) (by simpa [conjFpf] using (hslot_σ (f.val x) x).mpr hEq)
      · intro h1 y hEq
        have hEq' : mixedSlotOf ws.reverse (σ (f.val (σ.symm y))).val = mixedSlotOf ws.reverse (σ (σ.symm y)).val := by
          simpa [conjFpf] using hEq
        exact h1 (σ.symm y) ((hslot_σ (f.val (σ.symm y)) (σ.symm y)).mp hEq')
    have hrest : bRestriction ws.reverse (conjFpf σ f) hf2 = conjFpf τ (bRestriction ws f hf) := by
      apply Subtype.ext; funext j
      apply (bPosEmb ws.reverse).injective
      rw [bPosEmb_bRestriction]
      have h1 : bPosEmb ws.reverse j = σ (bPosEmb ws (τ.symm j)) := by simpa using (hσ_emb (τ.symm j)).symm
      rw [h1, conjFpf_apply, Equiv.symm_apply_apply, conjFpf_apply, ← hσ_emb, bPosEmb_bRestriction]
    have hconn_iff : fpfConnected (bRestriction ws.reverse (conjFpf σ f) hf2) ↔ fpfConnected (bRestriction ws f hf) := by
      rw [hrest, conjFpf_trans_finCongr hbc.symm (finRevEquiv (bCount ws))]
      have hcast_conn : ∀ {n m : ℕ} (hnm : n = m) (g : FpfInvolution n),
          fpfConnected (castFpf hnm g) ↔ fpfConnected g := by
        intro n m hnm g; subst hnm; rfl
      rw [hcast_conn, fpfConnected_conj_rev]
    have hcr : fpfCrossWeight (nativeQ q) (mixedColor ws.reverse) (conjFpf σ f) =
        fpfCrossWeight (nativeQ q) (mixedColor ws) f := by
      have hrev := fpfCrossWeight_conj_rev (nativeQ q) (nativeQ_symm q) (mixedColor ws) f hf
      rw [← hrev]
      unfold fpfCrossWeight
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun i =>
        Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
      have hcol_eq : ∀ u : Fin (mixedLen ws.reverse),
          mixedColor ws.reverse u = (mixedColor ws ∘ Fin.rev) (finCongr hlen u) := fun u => by
        have := hcol_σ (σ.symm u); rw [Equiv.apply_symm_apply] at this; exact this
      have hval_eq : ∀ u : Fin (mixedLen ws.reverse),
          ((conjFpf σ f).val u).val =
            ((conjFpf (finRevEquiv (mixedLen ws)) f).val (finCongr hlen u)).val := fun u => by
        simp [σ, conjFpf]
      have hlt_iff : (i < j ∧ j < (conjFpf σ f).val i ∧ (conjFpf σ f).val i < (conjFpf σ f).val j) ↔
          (finCongr hlen i < finCongr hlen j ∧
            finCongr hlen j < (conjFpf (finRevEquiv (mixedLen ws)) f).val (finCongr hlen i) ∧
            (conjFpf (finRevEquiv (mixedLen ws)) f).val (finCongr hlen i) <
              (conjFpf (finRevEquiv (mixedLen ws)) f).val (finCongr hlen j)) := by
        simp only [Fin.lt_def, hval_eq]; rfl
      rw [hcol_eq i, hcol_eq j]
      exact if_congr hlt_iff rfl rfl
    change (if noIntraMixed ws f ∧ fpfConnected (bRestriction ws f hf) then
        fpfCrossWeight (nativeQ q) (mixedColor ws) f else 0) =
      if noIntraMixed ws.reverse (conjFpf σ f) ∧ fpfConnected (bRestriction ws.reverse (conjFpf σ f) hf2) then
        fpfCrossWeight (nativeQ q) (mixedColor ws.reverse) (conjFpf σ f) else 0
    rw [hcr]
    by_cases hc : noIntraMixed ws f ∧ fpfConnected (bRestriction ws f hf)
    · rw [if_pos hc, if_pos ⟨hni_iff.mpr hc.1, hconn_iff.mpr hc.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨hni_iff.mp h.1, hconn_iff.mp h.2⟩)]
  · rw [dif_neg hf, dif_neg (mt hm_iff.mp hf)]

private theorem abWord_cycNext {r : ℕ} (hr : 0 < r) (ns : Fin r → ℕ) :
    ∃ tail : List (ℕ ⊕ Unit),
      abWord ns = Sum.inl (ns ⟨0, hr⟩) :: Sum.inr () :: tail ∧
      abWord (ns ∘ finCycNext) = tail ++ [Sum.inl (ns ⟨0, hr⟩), Sum.inr ()] := by
  cases r with
  | zero => omega
  | succ m =>
    let tail : List (ℕ ⊕ Unit) :=
      (List.ofFn fun i : Fin m => [Sum.inl (ns i.succ), Sum.inr ()]).flatten
    refine ⟨tail, ?_, ?_⟩
    · simp only [abWord, List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append, tail]
      rfl
    · have hfn : List.ofFn (fun i : Fin (m + 1) => [Sum.inl ((ns ∘ finCycNext) i), Sum.inr ()]) =
          List.ofFn (fun i : Fin m => [Sum.inl (ns i.succ), Sum.inr ()]) ++ [[Sum.inl (ns 0), Sum.inr ()]] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        congr 1
        · congr 1; funext j
          have hnext : finCycNext j.castSucc = j.succ := by
            apply Fin.ext; simp only [finCycNext, Fin.val_castSucc, Fin.val_succ]
            exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)
          simp [hnext]
        · have hlast : finCycNext (Fin.last m) = (0 : Fin (m + 1)) := by
            apply Fin.ext; simp [finCycNext]
          simp [hlast]
      unfold abWord
      rw [hfn, List.flatten_append, List.flatten_singleton]; rfl

private theorem abWord_reverse_eq_baWord_rev {r : ℕ} (ns : Fin r → ℕ) :
    (abWord ns).reverse = baWord (ns ∘ Fin.rev) := by
  induction r with
  | zero => simp [abWord, baWord]
  | succ m ih =>
    unfold abWord baWord
    rw [List.ofFn_succ, List.flatten_cons, List.reverse_append]
    have hrev2 : ([Sum.inl (ns 0), Sum.inr ()] : List (ℕ ⊕ Unit)).reverse = [Sum.inr (), Sum.inl (ns 0)] := rfl
    rw [hrev2]
    have htail := ih (fun i : Fin m => ns i.succ)
    unfold abWord baWord at htail
    rw [htail]
    have hfn : List.ofFn (fun i : Fin (m + 1) => [Sum.inr (), Sum.inl ((ns ∘ Fin.rev) i)]) =
        List.ofFn (fun i : Fin m => [Sum.inr (), Sum.inl (ns i.rev.succ)]) ++ [[Sum.inr (), Sum.inl (ns 0)]] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 1
      · congr 1; funext j
        have : j.castSucc.rev = j.rev.succ := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
        simp [this]
      · simp [Fin.rev_last]
    rw [hfn, List.flatten_append, List.flatten_singleton]; rfl

/-- Cyclic-shift invariance of `connectedBCoeff`: `C_k^B(ns ∘ finCycNext) = C_k^B(ns)`. -/
theorem connectedBCoeff_cyc (q : ℝ) {r : ℕ} (ns : Fin r → ℕ) :
    connectedBCoeff q (ns ∘ finCycNext) = connectedBCoeff q ns := by
  cases r with
  | zero =>
    have heq : (ns ∘ finCycNext) = ns := funext fun i => Fin.elim0 i
    rw [heq]
  | succ m =>
    obtain ⟨tail, h1, h2⟩ := abWord_cycNext (Nat.succ_pos m) ns
    have hcast_conn : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : FpfInvolution n₁),
        fpfConnected (castFpf h g) ↔ fpfConnected g := by
      intro n₁ n₂ h g; subst h; rfl
    have hcongrP : ∀ (w : List (ℕ ⊕ Unit)) (P₁ P₂ : FpfInvolution (bCount w) → Prop),
        (∀ g, P₁ g ↔ P₂ g) → fpfMixedWickSumB q w P₁ = fpfMixedWickSumB q w P₂ := fun w P₁ P₂ hP => by
      unfold fpfMixedWickSumB
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor w) f
      · rw [dif_pos hf, dif_pos hf]
        exact if_congr (and_congr_right fun _ => hP _) rfl rfl
      · rw [dif_neg hf, dif_neg hf]
    rw [← fpfMixedWickSumB_abWord_connected_eq_connectedBCoeff,
        ← fpfMixedWickSumB_abWord_connected_eq_connectedBCoeff]
    rw [hcongrP _ _ fpfConnected (fun g => hcast_conn _ g),
        hcongrP _ _ fpfConnected (fun g => hcast_conn _ g), h1, h2]
    have hstep1 := fpfMixedWickSumB_inl_append_eq_append_inl q (ns 0) (Sum.inr () :: tail) fpfConnected
    have hstep1' : fpfMixedWickSumB q (Sum.inl (ns 0) :: Sum.inr () :: tail) fpfConnected =
        fpfMixedWickSumB q ((Sum.inr () :: tail) ++ [Sum.inl (ns 0)]) fpfConnected := by
      have hL : fpfMixedWickSumB q (Sum.inl (ns 0) :: Sum.inr () :: tail)
          (fun h => fpfConnected (castFpf (by
            have hs : Sum.inl (ns 0) :: Sum.inr () :: tail = [Sum.inl (ns 0)] ++ (Sum.inr () :: tail) := rfl
            rw [hs, bCount_append, bCount_inl, zero_add]) h)) =
          fpfMixedWickSumB q (Sum.inl (ns 0) :: Sum.inr () :: tail) fpfConnected :=
        hcongrP _ _ fpfConnected (fun g => hcast_conn _ g)
      have hR : fpfMixedWickSumB q ((Sum.inr () :: tail) ++ [Sum.inl (ns 0)])
          (fun h => fpfConnected (castFpf (by rw [bCount_append, bCount_inl, add_zero]) h)) =
          fpfMixedWickSumB q ((Sum.inr () :: tail) ++ [Sum.inl (ns 0)]) fpfConnected :=
        hcongrP _ _ fpfConnected (fun g => hcast_conn _ g)
      rw [← hL, hstep1, hR]
    rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl, hstep1']
    have hstep2 := fpfMixedWickSumB_inr_append_eq_append_inr q (tail ++ [Sum.inl (ns 0)])
    have hlist : tail ++ [Sum.inl (ns 0)] ++ [Sum.inr ()] = tail ++ [Sum.inl (ns 0), Sum.inr ()] := by
      simp [List.append_assoc]
    rw [hlist] at hstep2
    exact hstep2.symm

/-- Reversal invariance of `connectedBCoeff`: `C_k^B(ns ∘ Fin.rev) = C_k^B(ns)`. -/
theorem connectedBCoeff_rev (q : ℝ) {r : ℕ} (ns : Fin r → ℕ) :
    connectedBCoeff q (ns ∘ Fin.rev) = connectedBCoeff q ns := by
  cases r with
  | zero =>
    have heq : (ns ∘ Fin.rev) = ns := funext fun i => Fin.elim0 i
    rw [heq]
  | succ m =>
    have hcast_conn : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : FpfInvolution n₁),
        fpfConnected (castFpf h g) ↔ fpfConnected g := by
      intro n₁ n₂ h g; subst h; rfl
    have hcongrP : ∀ (w : List (ℕ ⊕ Unit)) (P₁ P₂ : FpfInvolution (bCount w) → Prop),
        (∀ g, P₁ g ↔ P₂ g) → fpfMixedWickSumB q w P₁ = fpfMixedWickSumB q w P₂ := fun w P₁ P₂ hP => by
      unfold fpfMixedWickSumB
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : fpfMatches (mixedColor w) f
      · rw [dif_pos hf, dif_pos hf]
        exact if_congr (and_congr_right fun _ => hP _) rfl rfl
      · rw [dif_neg hf, dif_neg hf]
    have h1 := fpfMixedWickSumB_reverse_eq q (abWord ns)
    rw [abWord_reverse_eq_baWord_rev] at h1
    have hba : fpfMixedWickSumB q (baWord (ns ∘ Fin.rev)) fpfConnected =
        connectedBCoeff q ((ns ∘ Fin.rev) ∘ finCycPrev) := by
      rw [← fpfMixedWickSumB_baWord_connected_eq_connectedBCoeff q (Nat.succ_pos m) (ns ∘ Fin.rev)]
      exact (hcongrP _ _ fpfConnected (fun g => hcast_conn _ g)).symm
    have hab : fpfMixedWickSumB q (abWord ns) fpfConnected = connectedBCoeff q ns := by
      rw [← fpfMixedWickSumB_abWord_connected_eq_connectedBCoeff]
      exact (hcongrP _ _ fpfConnected (fun g => hcast_conn _ g)).symm
    rw [hba, hab] at h1
    have hcyc := connectedBCoeff_cyc q ((ns ∘ Fin.rev) ∘ finCycPrev)
    have hcomp : ((ns ∘ Fin.rev) ∘ finCycPrev) ∘ finCycNext = ns ∘ Fin.rev := by
      funext i; simp [finCycPrev_finCycNext]
    rw [hcomp] at hcyc
    exact hcyc.trans h1

/-- Cyclic-shift invariance of `nativeBCumulantDensity`. -/
theorem nativeBCumulantDensity_cyc {lam : ℝ} (hl : 0 < lam) {k : ℕ} (xs : Fin k → ℝ) :
    nativeBCumulantDensity hl (xs ∘ finCycNext) = nativeBCumulantDensity hl xs := by
  unfold nativeBCumulantDensity
  let e : (Fin k → ℕ) ≃ (Fin k → ℕ) := Equiv.arrowCongr (finCycEquiv k).symm (Equiv.refl ℕ)
  rw [← e.tsum_eq]
  refine tsum_congr fun ns => ?_
  have h1 : e ns = ns ∘ finCycNext := rfl
  have hcb : connectedBNormCoeff hl (e ns) = connectedBNormCoeff hl ns := by
    unfold connectedBNormCoeff
    have hden : (∏ i : Fin k, Real.sqrt (qFact (canonicalHeatQ lam) ((ns ∘ finCycNext) i))) =
        ∏ i : Fin k, Real.sqrt (qFact (canonicalHeatQ lam) (ns i)) :=
      Fintype.prod_equiv (finCycEquiv k) _ _ fun _ => rfl
    rw [h1, connectedBCoeff_cyc, hden]
  have hprod : (∏ i : Fin k, orthoQHermite lam (e ns i) ((xs ∘ finCycNext) i)) =
      ∏ i : Fin k, orthoQHermite lam (ns i) (xs i) :=
    Fintype.prod_equiv (finCycEquiv k) _ _ fun _ => rfl
  rw [hcb, hprod]

/-- Reversal invariance of `nativeBCumulantDensity`. -/
theorem nativeBCumulantDensity_rev {lam : ℝ} (hl : 0 < lam) {k : ℕ} (xs : Fin k → ℝ) :
    nativeBCumulantDensity hl (xs ∘ Fin.rev) = nativeBCumulantDensity hl xs := by
  unfold nativeBCumulantDensity
  let e : (Fin k → ℕ) ≃ (Fin k → ℕ) := Equiv.arrowCongr (finRevEquiv k) (Equiv.refl ℕ)
  rw [← e.tsum_eq]
  refine tsum_congr fun ns => ?_
  have h1 : e ns = ns ∘ Fin.rev := rfl
  have hcb : connectedBNormCoeff hl (e ns) = connectedBNormCoeff hl ns := by
    unfold connectedBNormCoeff
    have hden : (∏ i : Fin k, Real.sqrt (qFact (canonicalHeatQ lam) ((ns ∘ Fin.rev) i))) =
        ∏ i : Fin k, Real.sqrt (qFact (canonicalHeatQ lam) (ns i)) :=
      Fintype.prod_equiv (finRevEquiv k) _ _ fun _ => rfl
    rw [h1, connectedBCoeff_rev, hden]
  have hprod : (∏ i : Fin k, orthoQHermite lam (e ns i) ((xs ∘ Fin.rev) i)) =
      ∏ i : Fin k, orthoQHermite lam (ns i) (xs i) :=
    Fintype.prod_equiv (finRevEquiv k) _ _ fun i => by simp [e]
  rw [hcb, hprod]

/-- Cyclic-shift invariance of `nativeQCumulantDensity`. -/
theorem nativeQCumulantDensity_cyc {lam : ℝ} (hl : 0 < lam) {k : ℕ} (xs : Fin k → ℝ) :
    nativeQCumulantDensity hl (xs ∘ finCycNext) = nativeQCumulantDensity hl xs := by
  cases k with
  | zero => rfl
  | succ m =>
    change nativeBCumulantDensity hl (xs ∘ finCycNext) *
        (∏ i : Fin (m + 1), nativeHkerKernel lam ((xs ∘ finCycNext) i) ((xs ∘ finCycNext) (finCycNext i))) =
      nativeBCumulantDensity hl xs *
        (∏ i : Fin (m + 1), nativeHkerKernel lam (xs i) (xs (finCycNext i)))
    rw [nativeBCumulantDensity_cyc hl xs]
    congr 1
    exact Fintype.prod_equiv (finCycEquiv (m + 1)) _ _ fun _ => rfl

/-- Reversal invariance of `nativeQCumulantDensity`. -/
theorem nativeQCumulantDensity_rev {lam : ℝ} (hl : 0 < lam) {k : ℕ} (xs : Fin k → ℝ) :
    nativeQCumulantDensity hl (xs ∘ Fin.rev) = nativeQCumulantDensity hl xs := by
  cases k with
  | zero => rfl
  | succ m =>
    change nativeBCumulantDensity hl (xs ∘ Fin.rev) *
        (∏ i : Fin (m + 1), nativeHkerKernel lam ((xs ∘ Fin.rev) i) ((xs ∘ Fin.rev) (finCycNext i))) =
      nativeBCumulantDensity hl xs *
        (∏ i : Fin (m + 1), nativeHkerKernel lam (xs i) (xs (finCycNext i)))
    rw [nativeBCumulantDensity_rev hl xs]
    congr 1
    -- For `i : Fin (m + 1)`, `(finCycNext i).rev = finCycPrev (i.rev)`!
    let σ : Fin (m + 1) ≃ Fin (m + 1) := (finRevEquiv (m + 1)).trans (finCycEquiv (m + 1)).symm
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    have hnext : (finCycNext i).rev = σ i := by
      apply Fin.ext
      simp only [σ, Equiv.trans_apply, finRevEquiv_apply, finCycEquiv, Equiv.coe_fn_symm_mk,
        finCycNext, finCycPrev, Fin.val_rev]
      by_cases hlast : i.val + 1 < m + 1
      · rw [Nat.mod_eq_of_lt hlast, if_neg (by omega)]; omega
      · have : i.val + 1 = m + 1 := by have := i.isLt; omega
        rw [this, Nat.mod_self, if_pos (by omega)]
    have hcur : finCycNext (σ i) = i.rev := by
      simp [σ, finCycEquiv, finCycNext_finCycPrev]
    simp only [Function.comp_apply, hnext, ← hcur, nativeHkerKernel_symm]

end CumulantSymmetry

/-! ### Section 2: Markov Semigroup `P_θ^{⊗k}` on `ChebRep` -/

section MarkovChebRep

private theorem abs_tsum_le_tsum_abs' {ι : Type*} {f : ι → ℝ}
    (hf : Summable (fun i => |f i|)) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  have h1 : Summable (fun i => ‖f i‖) := hf.congr fun _ => (Real.norm_eq_abs _).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1

/-- Orthonormal `q`-Hermite tensor coefficient `⟨f, ⨂ e_{m_i}⟩_{L²(μ^k)}`. -/
def qHermiteCoeff {lam : ℝ} (hl : 0 < lam) {k : ℕ} (f : (Fin k → ℝ) → ℝ) (ms : Fin k → ℕ) : ℝ :=
  ∫ xs : Fin k → ℝ, f xs * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i))
    ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ))

/-- Markov semigroup `P_θ^{⊗k}` acting on `f : (Fin k → ℝ) → ℝ` via its `q`-Hermite expansion:
`P_θ^{⊗k} f(xs) = ∑_{ms} e^{-(∑ ms_i) θ} ⟨f, ⨂ e_{ms_i}⟩ ∏ e_{ms_i}(xs_i)`.
Well-defined for ALL `θ ≥ 0`, equals `f` at `θ = 0`, and equals the Mehler integral for `θ > 0`! -/
def markovKernelPow {lam : ℝ} (hl : 0 < lam) {k : ℕ} (θ : ℝ) (f : (Fin k → ℝ) → ℝ)
    (xs : Fin k → ℝ) : ℝ :=
  ∑' ms : Fin k → ℕ, Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ) *
    qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)

/-- Exact 1D `q`-Hermite expansion of any polynomial `P` of degree `≤ d` on `[-a, a]`. -/
theorem poly_eq_sum_orthoQHermite {lam : ℝ} (hl : 0 < lam) (d : ℕ) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    P.eval x = ∑ m ∈ Finset.range (d + 1),
      (∫ y, P.eval y * orthoQHermite lam m y ∂(qLaw hl : Measure ℝ)) * orthoQHermite lam m x := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hrec := qHermiteCoeffs_reconstruct q d P hdeg
  let c : Fin (d + 1) → ℝ := fun k =>
    (qHermiteCoeffs q d P).get (k.cast (qHermiteCoeffs_length q d P).symm) * Real.sqrt (qFact q k.val)
  have hP_ortho : ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      P.eval y = ∑ k : Fin (d + 1), c k * orthoQHermite lam k.val y := by
    intro y hy
    rw [hrec]
    rw [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, qHermitePoly_eval_eq_ortho hl k.val hy]
    dsimp only [c]; ring
  have hcoeff : ∀ m : Fin (d + 1),
      (∫ y, P.eval y * orthoQHermite lam m.val y ∂(qLaw hl : Measure ℝ)) = c m := by
    intro m
    have hae : (fun y => P.eval y * orthoQHermite lam m.val y) =ᵐ[(qLaw hl : Measure ℝ)]
        fun y => ∑ k : Fin (d + 1), c k * (orthoQHermite lam k.val y * orthoQHermite lam m.val y) := by
      filter_upwards [qLaw_ae_mem_Icc hl] with y hy
      rw [hP_ortho y hy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae hae, integral_finset_sum Finset.univ (fun k _ =>
      qLaw_integrable_of_continuousOn hl
        (continuous_const.mul ((orthoQHermite_continuous lam k.val).mul
          (orthoQHermite_continuous lam m.val))).continuousOn)]
    simp_rw [integral_const_mul, orthoQHermite_orthog hl]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      have hne : k.val ≠ m.val := fun h => hkm (Fin.ext h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hP_ortho x hx, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ => by rw [hcoeff m]

/-- Exact 1D `q`-Hermite expansion of the Chebyshev polynomial `T_n(x/a)` on `[-a, a]`. -/
theorem chebT_eq_sum_orthoQHermite {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (T ℝ (n : ℤ)).eval (x / bohrRawRadius lam) =
      ∑ m ∈ Finset.range (n + 1),
        (∫ y, (T ℝ (n : ℤ)).eval (y / bohrRawRadius lam) * orthoQHermite lam m y
          ∂(qLaw hl : Measure ℝ)) * orthoQHermite lam m x := by
  let a := bohrRawRadius lam
  let P : Polynomial ℝ := (T ℝ (n : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)
  have hP_eval : ∀ y : ℝ, P.eval y = (T ℝ (n : ℤ)).eval (y / a) := fun y => by
    simp [P, div_eq_inv_mul]
  have hP_deg : P.natDegree ≤ n := by
    have hT_deg : ∀ r : ℕ, (T ℝ (r : ℤ)).natDegree ≤ r := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        match r with
        | 0 => simp [Polynomial.Chebyshev.T_zero]
        | 1 => simp [Polynomial.Chebyshev.T_one]
        | j + 2 =>
          have h1 := ihr (j + 1) (by omega); have h0 := ihr j (by omega)
          have hrec : T ℝ ((j + 2 : ℕ) : ℤ) = 2 * Polynomial.X * T ℝ ((j + 1 : ℕ) : ℤ) - T ℝ (j : ℤ) := by
            simp [Nat.cast_add, Nat.cast_one, Polynomial.Chebyshev.T_add_two]
          rw [hrec]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (h0.trans (by omega)))
          calc (2 * Polynomial.X * T ℝ ((j + 1 : ℕ) : ℤ)).natDegree
              ≤ (2 * Polynomial.X).natDegree + (T ℝ ((j + 1 : ℕ) : ℤ)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + (j + 1) := by
                have h2x : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
                  Polynomial.natDegree_mul_le.trans (by simp)
                exact Nat.add_le_add h2x h1
            _ = j + 2 := by omega
    have hX_deg : (Polynomial.C a⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    calc P.natDegree
        ≤ (T ℝ (n : ℤ)).natDegree * (Polynomial.C a⁻¹ * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul (hT_deg n) hX_deg
      _ = n := mul_one n
  simpa only [hP_eval] using poly_eq_sum_orthoQHermite hl n P hP_deg hx

/-- Auxiliary summability of `∏ i, (ms i + 1)^p * r ^ (ms i)` for `0 ≤ r < 1`. -/
theorem summable_prod_poly_geom {k : ℕ} (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ms : Fin k → ℕ => ∏ i : Fin k, ((ms i : ℝ) + 1) ^ p * r ^ (ms i)) := by
  have h1d : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ p * r ^ m) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one p (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ p * r ^ (m + 1)) :=
      hpow.comp_injective Nat.succ_injective
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      have hm0 : m ≠ 0 := Finset.notMem_singleton.mp hm
      simp [zero_pow hm0]
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      refine (hshift.mul_left r⁻¹).congr fun m => ?_
      rw [pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hrpos.ne']
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k' ih =>
    have hmul := h1d.mul_of_nonneg ih (fun m => by positivity) (fun ms => Finset.prod_nonneg fun _ _ => by positivity)
    rw [← (Fin.consEquiv (fun _ : Fin (k' + 1) => ℕ)).summable_iff]
    exact hmul.congr fun p => by simp [Fin.prod_univ_succ]

/-- Exact 1D-to-`k`D product factorization of a `tsum` over `Fin k → ℕ` for nonnegative summable factors. -/
theorem tsum_prod_eq_prod_tsum_nonneg {k : ℕ} (g : Fin k → ℕ → ℝ)
    (hgnn : ∀ i m, 0 ≤ g i m) (hgs : ∀ i, Summable (g i)) :
    (∑' ms : Fin k → ℕ, ∏ i : Fin k, g i (ms i)) = ∏ i : Fin k, ∑' m : ℕ, g i m := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have htail_sum : Summable (fun ms : Fin k' → ℕ => ∏ i : Fin k', g i.succ (ms i)) := by
      have hgen : ∀ (t : ℕ) (f : Fin t → ℕ → ℝ), (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
          Summable (fun ms : Fin t → ℕ => ∏ i : Fin t, f i (ms i)) := by
        intro t
        induction t with
        | zero => intro _ _ _; exact (hasSum_fintype _).summable
        | succ t' iht =>
          intro f hfnn hfs
          have hm := (hfs 0).mul_of_nonneg (iht (fun i => f i.succ) (fun i => hfnn i.succ) (fun i => hfs i.succ))
            (hfnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hfnn _ _)
          rw [← (Fin.consEquiv (fun _ : Fin (t' + 1) => ℕ)).summable_iff]
          exact hm.congr fun p => by simp [Fin.prod_univ_succ]
      exact hgen k' (fun i => g i.succ) (fun i => hgnn i.succ) (fun i => hgs i.succ)
    rw [Fin.prod_univ_succ, ← ih (fun i => g i.succ) (fun i => hgnn i.succ) (fun i => hgs i.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (k' + 1) => ℕ)).tsum_eq]
    have hnorm0 : Summable (fun m => ‖g 0 m‖) :=
      (hgs 0).congr fun m => (abs_of_nonneg (hgnn 0 m)).symm.trans (Real.norm_eq_abs _).symm
    have hnorm1 : Summable (fun ms : Fin k' → ℕ => ‖∏ i : Fin k', g i.succ (ms i)‖) :=
      htail_sum.congr fun ms =>
        (abs_of_nonneg (Finset.prod_nonneg fun _ _ => hgnn _ _)).symm.trans (Real.norm_eq_abs _).symm
    rw [tsum_mul_tsum_of_summable_norm hnorm0 hnorm1]
    exact tsum_congr fun p => by simp [Fin.prod_univ_succ]

/-- Exact `q`-Hermite coefficient expansion of any `ChebRep lam k R f` (`1 < R`) on `[-a, a]^k`:
`markovKernelPow hl 0 f xs = f xs`. -/
theorem markovKernelPow_zero {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 < R)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelPow hl 0 f xs = f xs := by
  let μ := (qLaw hl : Measure ℝ)
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  let I1 (n m : ℕ) : ℝ := ∫ y, (T ℝ (n : ℤ)).eval (y / bohrRawRadius lam) * orthoQHermite lam m y ∂μ
  let G (ns ms : Fin k → ℕ) : ℝ :=
    c.coeff ns * (∏ i : Fin k, I1 (ns i) (ms i)) * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)
  -- Check double summability of `G ns ms`!
  have hdouble : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) => ‖G p.1 p.2‖) := by
    -- Bound `‖G ns ms‖ ≤ |c.coeff ns| * R^(∑ ns) * (qHermiteConst lam)^k * ∏ (ms i + 1) * R⁻¹^(ms i)`
    have hms_sum : Summable (fun ms : Fin k → ℕ =>
        (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) :=
      ((summable_prod_poly_geom 1 (inv_nonneg.mpr hR0.le) hRinv_lt).congr fun ms => by
        simp only [pow_one]).mul_left _
    have hprod_sum : Summable (fun p : (Fin k → ℕ) × (Fin k → ℕ) =>
        (|c.coeff p.1| * R ^ (∑ i : Fin k, p.1 i)) *
          ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1) * R⁻¹ ^ (p.2 i))) :=
      c.summable_weighted.mul_of_nonneg hms_sum
        (fun _ => by positivity) (fun _ => mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _)
          (Finset.prod_nonneg fun _ _ => by positivity))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod_sum
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    by_cases hle : ∀ i : Fin k, p.2 i ≤ p.1 i
    · have hI1 : (∏ i : Fin k, |I1 (p.1 i) (p.2 i)|) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
          abs_integral_chebT_mul_orthoQHermite_le_one hl (p.1 i) (p.2 i)
      have hE : (∏ i : Fin k, |orthoQHermite lam (p.2 i) (xs i)|) ≤
          (qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1) := by
        calc ∏ i : Fin k, |orthoQHermite lam (p.2 i) (xs i)|
            ≤ ∏ i : Fin k, (qHermiteConst lam * ((p.2 i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (p.2 i) (hxs i)
          _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hR_le : (1 : ℝ) ≤ R ^ (∑ i : Fin k, p.1 i) * ∏ i : Fin k, R⁻¹ ^ (p.2 i) := by
        rw [Finset.prod_pow_eq_pow_sum, inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hR0 _)]
        exact pow_le_pow_right₀ hR.le (Finset.sum_le_sum fun i _ => hle i)
      calc |c.coeff p.1| * (∏ i : Fin k, |I1 (p.1 i) (p.2 i)|) *
            (∏ i : Fin k, |orthoQHermite lam (p.2 i) (xs i)|)
          ≤ |c.coeff p.1| * 1 * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1)) := by
            gcongr
        _ = (|c.coeff p.1| * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1))) * 1 := by ring
        _ ≤ (|c.coeff p.1| * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1))) *
              (R ^ (∑ i : Fin k, p.1 i) * ∏ i : Fin k, R⁻¹ ^ (p.2 i)) :=
            mul_le_mul_of_nonneg_left hR_le (mul_nonneg (abs_nonneg _)
              (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity)))
        _ = (|c.coeff p.1| * R ^ (∑ i : Fin k, p.1 i)) *
              ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((p.2 i : ℝ) + 1) * R⁻¹ ^ (p.2 i)) := by
            rw [Finset.prod_mul_distrib]; ring
    · push_neg at hle
      obtain ⟨i₀, hi₀⟩ := hle
      have hz : I1 (p.1 i₀) (p.2 i₀) = 0 := integral_chebT_mul_orthoQHermite_eq_zero_of_lt hl hi₀
      have hprod0 : (∏ i : Fin k, |I1 (p.1 i) (p.2 i)|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hz, abs_zero])
      rw [hprod0, mul_zero, zero_mul]
      exact mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity))
  have hterm_sum : Summable (Function.uncurry G) := hdouble.of_norm
  have hrow_sum : ∀ ns, Summable (G ns) := fun ns =>
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hdouble).1 ns |>.of_norm
  have hcol_sum : ∀ ms, Summable (fun ns => G ns ms) := fun ms =>
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hdouble.prod_symm).1 ms |>.of_norm
  -- Column sum `∑' ns, G ns ms = qHermiteCoeff hl f ms * ∏ e_{ms i}(xs i)`!
  have hcol_eq : ∀ ms : Fin k → ℕ,
      (∑' ns : Fin k → ℕ, G ns ms) =
        qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i) := by
    intro ms
    -- Compute `qHermiteCoeff hl f ms = ∑' ns, c.coeff ns * ∏ I1 (ns i) (ms i)` using `integral_tsum`
    let Φ (ns : Fin k → ℕ) (ys : Fin k → ℝ) : ℝ :=
      c.coeff ns * (∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (ys i / bohrRawRadius lam)) *
        (∏ i : Fin k, orthoQHermite lam (ms i) (ys i))
    have hae_pi : ∀ᵐ ys ∂μk, ∀ i : Fin k, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
      ae_all_iff.mpr fun i =>
        (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
    have hΦ_meas : ∀ ns, AEStronglyMeasurable (Φ ns) μk := fun ns =>
      ((continuous_const.mul (continuous_finset_prod _ fun i _ =>
        (Polynomial.continuous _).comp ((continuous_apply i).div_const _))).mul
        (continuous_finset_prod _ fun i _ => (orthoQHermite_continuous lam (ms i)).comp (continuous_apply i))).aestronglyMeasurable
    have htsum_lint : (∑' ns : Fin k → ℕ, ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≠ ⊤ := by
      have hC_nn : 0 ≤ (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) :=
        mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity)
      have hbound : ∀ ns : Fin k → ℕ,
          (∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≤
            ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
              ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) := fun ns => by
        calc ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk
            ≤ ∫⁻ _ys, ENNReal.ofReal (|c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
                ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) ∂μk := by
              refine lintegral_mono_ae ?_
              filter_upwards [hae_pi] with ys hys
              rw [Real.enorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [Φ]; rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
              have hT : (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (ys i / bohrRawRadius lam)|) ≤ 1 :=
                Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
                  abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hys i)
              have hE : (∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|) ≤
                  (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
                calc ∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|
                    ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
                      Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hys i)
                  _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
              calc |c.coeff ns| * (∏ i : Fin k, |(T ℝ (ns i : ℤ)).eval (ys i / bohrRawRadius lam)|) *
                    (∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|)
                  ≤ |c.coeff ns| * 1 * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) := by gcongr
                _ ≤ |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) := by
                    gcongr; exact one_le_pow₀ hR.le
          _ = ENNReal.ofReal _ := by simp
      have hsum_r : Summable (fun ns : Fin k → ℕ =>
          |c.coeff ns| * R ^ (∑ i : Fin k, ns i) * ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) :=
        c.summable_weighted.mul_right _
      have hle : (∑' ns, ∫⁻ ys, ‖Φ ns ys‖ₑ ∂μk) ≤
          ENNReal.ofReal (∑' ns, |c.coeff ns| * R ^ (∑ i : Fin k, ns i) *
            ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) hC_nn) hsum_r]
        exact ENNReal.tsum_le_tsum hbound
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hcoeff_eq : qHermiteCoeff hl f ms = ∑' ns : Fin k → ℕ, c.coeff ns * ∏ i : Fin k, I1 (ns i) (ms i) := by
      unfold qHermiteCoeff
      have hae_eq : (fun ys : Fin k → ℝ => f ys * ∏ i : Fin k, orthoQHermite lam (ms i) (ys i)) =ᵐ[μk]
          fun ys => ∑' ns : Fin k → ℕ, Φ ns ys := by
        filter_upwards [hae_pi] with ys hys
        rw [c.eq_eval ys hys, ← tsum_mul_right]
      rw [integral_congr_ae hae_eq, integral_tsum hΦ_meas htsum_lint]
      refine tsum_congr fun ns => ?_
      have hrew : Φ ns = fun ys : Fin k → ℝ =>
          c.coeff ns * ∏ i : Fin k, ((T ℝ (ns i : ℤ)).eval (ys i / bohrRawRadius lam) * orthoQHermite lam (ms i) (ys i)) := by
        funext ys; dsimp only [Φ]; rw [Finset.prod_mul_distrib, mul_assoc]
      rw [hrew, integral_const_mul]
      congr 1
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun i y => (T ℝ (ns i : ℤ)).eval (y / bohrRawRadius lam) * orthoQHermite lam (ms i) y)
    rw [hcoeff_eq, ← tsum_mul_right]
  -- Row sum `∑' ms, G ns ms = c.coeff ns * ∏ T_{ns i}(xs i / a)`!
  have hrow_eq : ∀ ns : Fin k → ℕ,
      (∑' ms : Fin k → ℕ, G ns ms) =
        c.coeff ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
    intro ns
    let box : Finset (Fin k → ℕ) := Fintype.piFinset fun i : Fin k => Finset.range (ns i + 1)
    rw [tsum_eq_sum (s := box) (fun ms hms => ?_)]
    · simp only [G, mul_assoc, ← Finset.mul_sum]
      congr 1
      calc ∑ ms ∈ box, (∏ i : Fin k, I1 (ns i) (ms i)) * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)
          = ∑ ms ∈ box, ∏ i : Fin k, (I1 (ns i) (ms i) * orthoQHermite lam (ms i) (xs i)) := by
              refine Finset.sum_congr rfl fun ms _ => (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin k, ∑ m ∈ Finset.range (ns i + 1), I1 (ns i) m * orthoQHermite lam m (xs i) := by
              rw [Finset.prod_univ_sum]
        _ = ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) :=
              Finset.prod_congr rfl fun i _ => (chebT_eq_sum_orthoQHermite hl (ns i) (hxs i)).symm
    · have hex : ∃ i : Fin k, ns i < ms i := by
        by_contra hall; push_neg at hall
        apply hms
        exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hall i))
      obtain ⟨i₀, hi₀⟩ := hex
      have hz : I1 (ns i₀) (ms i₀) = 0 := integral_chebT_mul_orthoQHermite_eq_zero_of_lt hl hi₀
      dsimp only [G]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz, mul_zero, zero_mul]
  unfold markovKernelPow
  simp only [mul_zero, Real.exp_zero, one_mul]
  simp_rw [← hcol_eq]
  rw [Summable.tsum_comm' hterm_sum hrow_sum hcol_sum]
  simp_rw [hrow_eq]
  exact (c.eq_eval xs hxs).symm

/-- For every `θ > 0` and every `ChebRep lam k R f` (`1 < R`), `markovKernelPow hl θ f xs`
equals the exact Mehler integral `∫ ys, f ys * ∏ mehlerKernel (exp (-θ)) (xs i) (ys i) dμ^k`! -/
theorem markovKernelPow_pos_eq_integral {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R : ℝ} (hR : 1 < R)
    {θ : ℝ} (hθ : 0 < θ) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    {xs : Fin k → ℝ} (hxs : ∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    markovKernelPow hl θ f xs =
      ∫ ys : Fin k → ℝ, f ys * (∏ i : Fin k, mehlerKernel lam (Real.exp (-θ)) (xs i) (ys i))
        ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ)) := by
  let μ := (qLaw hl : Measure ℝ)
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => μ
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure μk := inferInstance
  let r := Real.exp (-θ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hae_pi : ∀ᵐ ys ∂μk, ∀ i : Fin k, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
  -- Uniform sup bound on `mehlerKernel lam r (xs i) y` for `y ∈ [-a, a]` (continuous on compact `Icc`)
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Fin k, ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      |mehlerKernel lam r (xs i) y| ≤ M := by
    have hbd : ∀ i : Fin k, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        |mehlerKernel lam r (xs i) y| ≤ M_i := fun i => by
      obtain ⟨M_i, hMi⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (mehlerKernel_continuousOn_right hl hr0 hr1 (hxs i)).abs
      exact ⟨max 0 M_i, le_max_left _ _, fun y hy =>
        (by simpa [Real.norm_eq_abs, abs_abs] using hMi y hy : |mehlerKernel lam r (xs i) y| ≤ M_i).trans (le_max_right _ _)⟩
    choose M_i hMi_nn hMi using hbd
    refine ⟨∑ i : Fin k, M_i i, Finset.sum_nonneg fun i _ => hMi_nn i, fun i y hy => ?_⟩
    exact (hMi i y hy).trans (Finset.single_le_sum (fun j _ => hMi_nn j) (Finset.mem_univ i))
  obtain ⟨M, hM_nn, hM_le⟩ := hM_ex
  let Ψ (ms : Fin k → ℕ) (ys : Fin k → ℝ) : ℝ :=
    qHermiteCoeff hl f ms * (∏ i : Fin k, orthoQHermite lam (ms i) (ys i)) *
      (∏ i : Fin k, mehlerKernel lam r (xs i) (ys i))
  have hΨ_meas : ∀ ms, AEStronglyMeasurable (Ψ ms) μk := fun ms => by
    let S := Set.pi Set.univ fun _ : Fin k => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hS_ae : ∀ᵐ ys ∂μk, ys ∈ S := hae_pi.mono fun ys hys i _ => hys i
    have hcontS : ContinuousOn (Ψ ms) S :=
      (continuousOn_const.mul (continuousOn_finset_prod _ fun i _ =>
        (orthoQHermite_continuous lam (ms i)).continuousOn.comp (continuous_apply i).continuousOn
          (fun _ _ => Set.mem_univ _))).mul
        (continuousOn_finset_prod _ fun i _ =>
          (mehlerKernel_continuousOn_right hl hr0 hr1 (hxs i)).comp (continuous_apply i).continuousOn
            fun ys hys => hys i (Set.mem_univ i))
    rw [← Measure.restrict_eq_self_of_ae_mem hS_ae]
    exact hcontS.aestronglyMeasurable hS_meas
  have htsum_lint : (∑' ms : Fin k → ℕ, ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≠ ⊤ := by
    have hsum_maj : Summable (fun ms : Fin k → ℕ =>
        c.norm * (qHermiteConst lam) ^ k * M ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) :=
      ((summable_prod_poly_geom 1 (inv_nonneg.mpr hR0.le) hRinv_lt).congr fun ms => by
        simp only [pow_one]).mul_left _
    have hbound : ∀ ms : Fin k → ℕ,
        (∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≤
          ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * M ^ k *
            ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) := fun ms => by
      calc ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk
          ≤ ∫⁻ _ys, ENNReal.ofReal (c.norm * (qHermiteConst lam) ^ k * M ^ k *
              ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) ∂μk := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_pi] with ys hys
            rw [Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [Ψ]; rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
            have hqC : |qHermiteCoeff hl f ms| ≤ c.norm * R⁻¹ ^ (∑ i : Fin k, ms i) :=
              c.orthoQHermite_inner_le hl hR.le ms
            have hE : (∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|) ≤
                (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
              calc ∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|
                  ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
                    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hys i)
                _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            have hK : (∏ i : Fin k, |mehlerKernel lam r (xs i) (ys i)|) ≤ M ^ k := by
              calc ∏ i : Fin k, |mehlerKernel lam r (xs i) (ys i)|
                  ≤ ∏ _i : Fin k, M := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hM_le i (ys i) (hys i)
                _ = M ^ k := by rw [Finset.prod_const, Finset.card_fin]
            calc |qHermiteCoeff hl f ms| * (∏ i : Fin k, |orthoQHermite lam (ms i) (ys i)|) *
                  (∏ i : Fin k, |mehlerKernel lam r (xs i) (ys i)|)
                ≤ (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
                    ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) * M ^ k := by
                  refine mul_le_mul (mul_le_mul hqC hE (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (mul_nonneg (c.norm_nonneg hR0.le) (by positivity))) hK
                    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (mul_nonneg (mul_nonneg (c.norm_nonneg hR0.le) (by positivity))
                      (mul_nonneg (pow_nonneg (qHermiteConst_pos hl).le _) (Finset.prod_nonneg fun _ _ => by positivity)))
              _ = c.norm * (qHermiteConst lam) ^ k * M ^ k *
                    ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
        _ = ENNReal.ofReal _ := by simp
    have hle : (∑' ms : Fin k → ℕ, ∫⁻ ys, ‖Ψ ms ys‖ₑ ∂μk) ≤
        ENNReal.ofReal (∑' ms : Fin k → ℕ, c.norm * (qHermiteConst lam) ^ k * M ^ k *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun ms =>
        mul_nonneg (mul_nonneg (mul_nonneg (c.norm_nonneg hR0.le) (pow_nonneg (qHermiteConst_pos hl).le _))
          (pow_nonneg hM_nn _)) (Finset.prod_nonneg fun _ _ => by positivity)) hsum_maj]
      exact ENNReal.tsum_le_tsum hbound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae_eq : (fun ys : Fin k → ℝ => f ys * ∏ i : Fin k, mehlerKernel lam r (xs i) (ys i)) =ᵐ[μk]
      fun ys => ∑' ms : Fin k → ℕ, Ψ ms ys := by
    filter_upwards [hae_pi] with ys hys
    have h0 := markovKernelPow_zero hl hR c hys
    unfold markovKernelPow at h0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    rw [← h0, ← tsum_mul_right]
  rw [integral_congr_ae hae_eq, integral_tsum hΨ_meas htsum_lint]
  unfold markovKernelPow
  refine tsum_congr fun ms => ?_
  have hrew : Ψ ms = fun ys : Fin k → ℝ =>
      qHermiteCoeff hl f ms * ∏ i : Fin k, (orthoQHermite lam (ms i) (ys i) * mehlerKernel lam r (xs i) (ys i)) := by
    funext ys; dsimp only [Ψ]; rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hrew, integral_const_mul]
  have hfac := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ)
    (fun i y => orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y)
  rw [hfac]
  have heig : (∏ i : Fin k, ∫ y, orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y ∂μ) =
      Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ) * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i) := by
    have h1 : ∀ i : Fin k,
        (∫ y, orthoQHermite lam (ms i) y * mehlerKernel lam r (xs i) y ∂μ) =
          r ^ (ms i) * orthoQHermite lam (ms i) (xs i) := fun i =>
      orthoQHermite_mehler_eigen hl hr0 hr1 (ms i) (hxs i)
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [heig]; ring

/-- Explicit geometric constant bounding the `ChebRep` radius-shrinking map `R → R₁` (`1 < R₁ < R`). -/
def markovChebFactor (lam : ℝ) (k : ℕ) (R₁ R : ℝ) : ℝ :=
  ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ k *
    (∑' m : ℕ, ((m : ℝ) + 1) * (R₁ / R) ^ m) ^ k

theorem markovChebFactor_nonneg {lam : ℝ} (hl : 0 < lam) (k : ℕ) {R₁ R : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : 0 < R) : 0 ≤ markovChebFactor lam k R₁ R := by
  unfold markovChebFactor
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (pow_nonneg hB.le 3)) k)
    (pow_nonneg (tsum_nonneg fun m => by positivity) k)

/-- Explicit geometric constant for the `O(θ)` Lipschitz norm of `(P_θ^{⊗k} - I)` in `ChebRep lam k R₁`. -/
def markovDiffChebFactor (lam : ℝ) (k : ℕ) (R₁ R : ℝ) : ℝ :=
  ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ k *
    ∑' ms : Fin k → ℕ, ((∑ i : Fin k, ms i : ℕ) : ℝ) *
      ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)

theorem markovDiffChebFactor_nonneg {lam : ℝ} (hl : 0 < lam) (k : ℕ) {R₁ R : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : 0 < R) : 0 ≤ markovDiffChebFactor lam k R₁ R := by
  unfold markovDiffChebFactor
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (pow_nonneg hB.le 3)) k)
    (tsum_nonneg fun ms => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity))

/-- General spectral multiplier `∑' ms, w ms * qHermiteCoeff hl f ms * ∏ e_{ms i}(xs i)` in `ChebRep lam k R₁`
when `|w ms| ≤ W₀ * (∑ ms_i)^p` (`p ∈ {0, 1}`), for ANY `1 ≤ R₁ < R`! -/
private theorem spectralMult_chebRep_aux {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R₁ R : ℝ}
    (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f)
    (w : (Fin k → ℕ) → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (p : ℕ)
    (hw : ∀ ms : Fin k → ℕ, |w ms| ≤ W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) :
    ∃ c' : ChebRep lam k R₁ (fun xs =>
      ∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)),
      c'.norm ≤ W₀ * c.norm * ((canonicalHeatPochhammer lam ^ 3)⁻¹) ^ k *
        ∑' ms : Fin k → ℕ, ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR0 : 0 < R := lt_trans hR₁0 hRlt
  have hR1 : 1 < R := lt_of_le_of_lt hR₁ hRlt
  have hr0 : 0 ≤ R₁ / R := div_nonneg hR₁0.le hR0.le
  have hr1 : R₁ / R < 1 := (div_lt_one hR0).mpr hRlt
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  -- Expand each `orthoQHermite lam n` via `orthoQHermite_chebRep hl R₁ n`
  let e1 (n m : ℕ) : ℝ := (orthoQHermite_chebRep hl R₁ n).coeff (fun _ => m)
  let cProd (ms ns : Fin k → ℕ) : ℝ := ∏ i : Fin k, e1 (ms i) (ns i)
  have he1_sum : ∀ n : ℕ, Summable (fun m : ℕ => |e1 n m| * R₁ ^ m) ∧
      (∑' m : ℕ, |e1 n m| * R₁ ^ m) ≤ (B ^ 3)⁻¹ * ((n : ℝ) + 1) * R₁ ^ n := fun n => by
    let eqv : ℕ ≃ (Fin 1 → ℕ) :=
      { toFun := fun m _ => m, invFun := fun g => g 0, left_inv := fun _ => rfl,
        right_inv := fun g => by ext i; fin_cases i; rfl }
    have hs := (orthoQHermite_chebRep hl R₁ n).summable_weighted
    rw [← eqv.summable_iff] at hs
    have hs' : Summable (fun m : ℕ => |e1 n m| * R₁ ^ m) :=
      hs.congr fun m => by simp [e1, eqv]
    have hbd := orthoQHermite_chebRep_norm_le hl hR₁ n
    unfold ChebRep.norm at hbd
    rw [← eqv.tsum_eq] at hbd
    exact ⟨hs', (tsum_congr fun m => by simp [e1, eqv]).le.trans hbd⟩
  have hcProd_sum : ∀ ms : Fin k → ℕ,
      Summable (fun ns : Fin k → ℕ => |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ∧
      (∑' ns : Fin k → ℕ, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ≤
        ((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i) := by
    intro ms
    have hrew : (fun ns : Fin k → ℕ => |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        fun ns => ∏ i : Fin k, (|e1 (ms i) (ns i)| * R₁ ^ (ns i)) := by
      funext ns; dsimp only [cProd]; rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    rw [hrew]
    have hgen : ∀ (t : ℕ) (g : Fin t → ℕ → ℝ), (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
        Summable (fun ns : Fin t → ℕ => ∏ i : Fin t, g i (ns i)) := by
      intro t
      induction t with
      | zero => intro _ _ _; exact (hasSum_fintype _).summable
      | succ t' iht =>
        intro g hgnn hgs
        have hm := (hgs 0).mul_of_nonneg (iht (fun i => g i.succ) (fun i => hgnn i.succ) (fun i => hgs i.succ))
          (hgnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hgnn _ _)
        rw [← (Fin.consEquiv (fun _ : Fin (t' + 1) => ℕ)).summable_iff]
        exact hm.congr fun p => by simp [Fin.prod_univ_succ]
    refine ⟨hgen k (fun i m => |e1 (ms i) m| * R₁ ^ m) (fun _ _ => by positivity) (fun i => (he1_sum (ms i)).1), ?_⟩
    rw [tsum_prod_eq_prod_tsum_nonneg _ (fun _ _ => by positivity) (fun i => (he1_sum (ms i)).1)]
    calc ∏ i : Fin k, ∑' m : ℕ, |e1 (ms i) m| * R₁ ^ m
        ≤ ∏ i : Fin k, ((B ^ 3)⁻¹ * ((ms i : ℝ) + 1) * R₁ ^ (ms i)) :=
          Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => by positivity) fun i _ => (he1_sum (ms i)).2
      _ = ((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  -- Summability of the outer `ms` bound:
  have houter_sum : Summable (fun ms : Fin k → ℕ =>
      ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
    have hdom : Summable (fun ms : Fin k → ℕ =>
        (∏ i : Fin k, ((ms i : ℝ) + 1) ^ (p + 1) * (R₁ / R) ^ (ms i))) :=
      summable_prod_poly_geom (p + 1) hr0 hr1
    refine Summable.of_nonneg_of_le (fun ms => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p)
      (Finset.prod_nonneg fun _ _ => by positivity)) (fun ms => ?_) hdom
    have hsum_le_prod : ((∑ i : Fin k, ms i : ℕ) : ℝ) ≤ ∏ i : Fin k, ((ms i : ℝ) + 1) := by
      have hgen : ∀ (t : ℕ) (a : Fin t → ℕ), ((∑ i : Fin t, a i : ℕ) : ℝ) ≤ ∏ i : Fin t, ((a i : ℝ) + 1) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t' iht =>
          intro a
          rw [Fin.sum_univ_succ, Nat.cast_add, Fin.prod_univ_succ]
          have h1 : (1 : ℝ) ≤ ∏ i : Fin t', ((a i.succ : ℝ) + 1) := by
            calc (1 : ℝ) = ∏ _i : Fin t', (1 : ℝ) := (Finset.prod_const_one).symm
              _ ≤ ∏ i : Fin t', ((a i.succ : ℝ) + 1) :=
                  Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => by
                    linarith [Nat.cast_nonneg (α := ℝ) (a i.succ)]
          have h2 : (1 : ℝ) ≤ (a 0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (a 0)]
          nlinarith [iht (fun i => a i.succ), Nat.cast_nonneg (α := ℝ) (a 0)]
      exact hgen k ms
    have hpow_le : ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p ≤ ∏ i : Fin k, ((ms i : ℝ) + 1) ^ p :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le_prod p).trans_eq (Finset.prod_pow _ _ _).symm
    calc ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)
        ≤ (∏ i : Fin k, ((ms i : ℝ) + 1) ^ p) * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) :=
          mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ i : Fin k, ((ms i : ℝ) + 1) ^ (p + 1) * (R₁ / R) ^ (ms i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by rw [pow_succ']; ring
  -- Double summability of `|w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ ns)`
  have hdouble : Summable (fun q : (Fin k → ℕ) × (Fin k → ℕ) =>
      |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * R₁ ^ (∑ i : Fin k, q.2 i)) := by
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    refine ⟨fun ms => ((hcProd_sum ms).1.mul_left |w ms * qHermiteCoeff hl f ms|).congr fun ns => by ring, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun ms => ?_)
      (houter_sum.mul_left (W₀ * c.norm * ((B ^ 3)⁻¹) ^ k))
    have hrew : (∑' ns, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        |w ms * qHermiteCoeff hl f ms| * ∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
    rw [hrew, abs_mul]
    calc |w ms| * |qHermiteCoeff hl f ms| * (∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
        ≤ (W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) * (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
            (((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i)) := by
          refine mul_le_mul (mul_le_mul (hw ms) (c.orthoQHermite_inner_le hl hR1.le ms)
            (abs_nonneg _) (by positivity)) (hcProd_sum ms).2 (tsum_nonneg fun _ => by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
      _ = W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
            (((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv, mul_pow]; ring
  let coeff' : (Fin k → ℕ) → ℝ := fun ns => ∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * cProd ms ns
  have hsum_w : Summable (fun ns : Fin k → ℕ => |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)) := by
    have hswap := hdouble.prod_symm
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ns => ?_) houter
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ns
    have hinner : Summable (fun ms => |w ms * qHermiteCoeff hl f ms * cProd ms ns|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ms => ?_) hcol
      rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₁)
    calc |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)
        ≤ (∑' ms, |w ms * qHermiteCoeff hl f ms * cProd ms ns|) * R₁ ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_right (abs_tsum_le_tsum_abs' hinner) (by positivity)
      _ = ∑' ms, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
          rw [← tsum_mul_right]; exact tsum_congr fun _ => by rw [abs_mul]
  have heq_eval : ∀ (xs : Fin k → ℝ),
      (∀ i : Fin k, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      (∑' ms : Fin k → ℕ, w ms * qHermiteCoeff hl f ms * ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) =
        ∑' ns : Fin k → ℕ, coeff' ns * ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam) := by
    intro xs hxs
    let Tprod (ns : Fin k → ℕ) : ℝ := ∏ i : Fin k, (T ℝ (ns i : ℤ)).eval (xs i / bohrRawRadius lam)
    have hT_le : ∀ ns, |Tprod ns| ≤ 1 := fun ns => by
      dsimp only [Tprod]; rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
        abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
    let G : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun ms ns => w ms * qHermiteCoeff hl f ms * cProd ms ns * Tprod ns
    have hG_sum : Summable (Function.uncurry G) := by
      refine Summable.of_norm_bounded hdouble fun q => ?_
      dsimp only [Function.uncurry, G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * |Tprod q.2|
          ≤ |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w q.1 * qHermiteCoeff hl f q.1| * |cProd q.1 q.2| * R₁ ^ (∑ i : Fin k, q.2 i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hrow_s : ∀ ms, Summable (G ms) := fun ms => by
      have hmaj : Summable (fun ns : Fin k → ℕ =>
          |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) :=
        ((hcProd_sum ms).1.mul_left |w ms * qHermiteCoeff hl f ms|).congr fun ns => by ring
      refine Summable.of_norm_bounded hmaj fun ns => ?_
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * |Tprod ns|
          ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hcol_s : ∀ ns, Summable (fun ms => G ms ns) := fun ns => by
      have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble.prod_symm).1 ns
      refine Summable.of_norm_bounded hcol fun ms => ?_
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * |Tprod ns|
          ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * 1 := mul_le_mul_of_nonneg_left (hT_le _) (by positivity)
        _ ≤ |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (by positivity)
    have hrow_eq : ∀ ms : Fin k → ℕ,
        w ms * qHermiteCoeff hl f ms * (∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) =
          ∑' ns : Fin k → ℕ, G ms ns := by
      intro ms
      have h1d : ∀ i : Fin k, orthoQHermite lam (ms i) (xs i) =
          ∑' n : ℕ, e1 (ms i) n * (T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam) := fun i => by
        let eqv : ℕ ≃ (Fin 1 → ℕ) :=
          { toFun := fun m _ => m, invFun := fun g => g 0, left_inv := fun _ => rfl,
            right_inv := fun g => by ext j; fin_cases j; rfl }
        have h := (orthoQHermite_chebRep hl R₁ (ms i)).eq_eval (fun _ => xs i) (fun _ => hxs i)
        rw [← eqv.tsum_eq] at h
        simpa [e1, eqv] using h
      have h1d_sum : ∀ i : Fin k, Summable (fun n : ℕ => |e1 (ms i) n * (T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)|) := fun i => by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (he1_sum (ms i)).1
        rw [abs_mul]
        have hT1 : |(T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)| ≤ 1 :=
          abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i)
        calc |e1 (ms i) n| * |(T ℝ (n : ℤ)).eval (xs i / bohrRawRadius lam)|
            ≤ |e1 (ms i) n| * 1 := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
          _ ≤ |e1 (ms i) n| * R₁ ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hR₁) (abs_nonneg _)
      have hprod_tsum : ∀ (r : ℕ) (g : Fin r → ℕ → ℝ), (∀ i, Summable (fun n => |g i n|)) →
          (∏ i : Fin r, ∑' n : ℕ, g i n) = ∑' ns : Fin r → ℕ, ∏ i : Fin r, g i (ns i) := by
        intro r
        induction r with
        | zero => intro _ _; simp
        | succ r' ihr =>
          intro g hgs
          rw [Fin.prod_univ_succ, ihr (fun i => g i.succ) (fun i => hgs i.succ)]
          have htail_abs : Summable (fun ns : Fin r' → ℕ => |∏ i : Fin r', g i.succ (ns i)|) := by
            have hgen : ∀ (t : ℕ) (u : Fin t → ℕ → ℝ), (∀ i n, 0 ≤ u i n) → (∀ i, Summable (u i)) →
                Summable (fun ns : Fin t → ℕ => ∏ i : Fin t, u i (ns i)) := by
              intro t
              induction t with
              | zero => intro _ _ _; exact (hasSum_fintype _).summable
              | succ t' iht =>
                intro u hunn hus
                have hm := (hus 0).mul_of_nonneg (iht (fun i => u i.succ) (fun i => hunn i.succ) (fun i => hus i.succ))
                  (hunn 0) (fun _ => Finset.prod_nonneg fun _ _ => hunn _ _)
                rw [← (Fin.consEquiv (fun _ : Fin (t' + 1) => ℕ)).summable_iff]
                exact hm.congr fun q => by simp [Fin.prod_univ_succ]
            exact (hgen r' (fun i n => |g i.succ n|) (fun _ _ => abs_nonneg _) (fun i => hgs i.succ)).congr
              fun ns => (Finset.abs_prod _ _).symm
          rw [tsum_mul_tsum_of_summable_norm ((hgs 0).congr fun _ => (Real.norm_eq_abs _).symm)
            (htail_abs.congr fun _ => (Real.norm_eq_abs _).symm),
            ← (Fin.consEquiv (fun _ : Fin (r' + 1) => ℕ)).tsum_eq]
          exact tsum_congr fun q => by simp [Fin.prod_univ_succ]
      simp_rw [h1d]
      rw [hprod_tsum k _ h1d_sum, ← tsum_mul_left]
      exact tsum_congr fun ns => by dsimp only [G, cProd, Tprod]; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hrow_eq]
    rw [← Summable.tsum_comm' hG_sum hrow_s hcol_s]
    exact tsum_congr fun ns => by dsimp only [coeff', G, Tprod]; rw [← tsum_mul_right]
  let c' : ChebRep lam k R₁ _ := ⟨coeff', hsum_w, heq_eval⟩
  refine ⟨c', ?_⟩
  -- Norm bound via Tonelli (`Summable.tsum_comm'`)
  have hswap := hdouble.prod_symm
  have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).2
  have houter1 := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble).2
  have hnorm_le1 : c'.norm ≤ ∑' ns : Fin k → ℕ, ∑' ms : Fin k → ℕ,
      |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
    refine hsum_w.tsum_le_tsum (fun ns => ?_) houter
    have hcol := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1 ns
    have hinner : Summable (fun ms => |w ms * qHermiteCoeff hl f ms * cProd ms ns|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ms => ?_) hcol
      rw [abs_mul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₁)
    calc |coeff' ns| * R₁ ^ (∑ i : Fin k, ns i)
        ≤ (∑' ms, |w ms * qHermiteCoeff hl f ms * cProd ms ns|) * R₁ ^ (∑ i : Fin k, ns i) :=
          mul_le_mul_of_nonneg_right (abs_tsum_le_tsum_abs' hinner) (by positivity)
      _ = ∑' ms, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
          rw [← tsum_mul_right]; exact tsum_congr fun _ => by rw [abs_mul]
  have hcomm_norm : (∑' ms : Fin k → ℕ, ∑' ns : Fin k → ℕ,
        |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
      ∑' ns : Fin k → ℕ, ∑' ms : Fin k → ℕ,
        |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) :=
    (Summable.tsum_comm' (f := fun ms ns => |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
      hdouble
      (((summable_prod_of_nonneg (fun _ => by positivity)).mp hdouble).1)
      (((summable_prod_of_nonneg (fun _ => by positivity)).mp hswap).1)).symm
  have hnorm_le2 : (∑' ms : Fin k → ℕ, ∑' ns : Fin k → ℕ,
      |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) ≤
      W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
        ∑' ms : Fin k → ℕ, ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p *
          ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i) := by
    rw [← tsum_mul_left]
    refine houter1.tsum_le_tsum (fun ms => ?_) (houter_sum.mul_left _)
    have hrew : (∑' ns, |w ms * qHermiteCoeff hl f ms| * |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i)) =
        |w ms * qHermiteCoeff hl f ms| * ∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i) := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
    rw [hrew, abs_mul]
    calc |w ms| * |qHermiteCoeff hl f ms| * (∑' ns, |cProd ms ns| * R₁ ^ (∑ i : Fin k, ns i))
        ≤ (W₀ * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p) * (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
            (((B ^ 3)⁻¹) ^ k * (∏ i : Fin k, ((ms i : ℝ) + 1)) * R₁ ^ (∑ i : Fin k, ms i)) := by
          refine mul_le_mul (mul_le_mul (hw ms) (c.orthoQHermite_inner_le hl hR1.le ms)
            (abs_nonneg _) (by positivity)) (hcProd_sum ms).2 (tsum_nonneg fun _ => by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
      _ = W₀ * c.norm * ((B ^ 3)⁻¹) ^ k *
            (((∑ i : Fin k, ms i : ℕ) : ℝ) ^ p * ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv, mul_pow]; ring
  exact hnorm_le1.trans (hcomm_norm.symm.le.trans hnorm_le2)

/-- Uniform `ChebRep lam k R₁` representation of `markovKernelPow hl θ f` for ALL `θ ≥ 0` and `1 ≤ R₁ < R`! -/
theorem markovKernelPow_chebRep {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R₁ R : ℝ}
    (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ∃ c' : ChebRep lam k R₁ (markovKernelPow hl θ f),
      c'.norm ≤ markovChebFactor lam k R₁ R * c.norm := by
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR0 : 0 < R := lt_trans hR₁0 hRlt
  have hr0 : 0 ≤ R₁ / R := div_nonneg hR₁0.le hR0.le
  have hr1 : R₁ / R < 1 := (div_lt_one hR0).mpr hRlt
  obtain ⟨c', hc'⟩ := spectralMult_chebRep_aux hl hR₁ hRlt c
    (fun ms => Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ)) 1 zero_le_one 0 (fun ms => by
      rw [pow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin k, ms i)]))
  refine ⟨c', hc'.trans_eq ?_⟩
  have hprod_eq : (∑' ms : Fin k → ℕ, ∏ i : Fin k, ((ms i : ℝ) + 1) * (R₁ / R) ^ (ms i)) =
      (∑' m : ℕ, ((m : ℝ) + 1) * (R₁ / R) ^ m) ^ k := by
    have h1d : Summable (fun m : ℕ => ((m : ℝ) + 1) * (R₁ / R) ^ m) := by
      have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R₁ / R)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
      have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 1 * (R₁ / R) ^ (m + 1)) :=
        hpow.comp_injective Nat.succ_injective
      have hrpos : 0 < R₁ / R := div_pos hR₁0 hR0
      refine (hshift.mul_left (R₁ / R)⁻¹).congr fun m => ?_
      rw [pow_one, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hrpos.ne']
    rw [tsum_prod_eq_prod_tsum_nonneg (fun _ m => ((m : ℝ) + 1) * (R₁ / R) ^ m)
      (fun _ _ => by positivity) (fun _ => h1d), Finset.prod_const, Finset.card_fin]
  simp only [pow_zero, one_mul, hprod_eq, markovChebFactor]
  ring

/-- `O(θ)` Lipschitz `ChebRep lam k R₁` representation of `markovKernelPow hl θ₁ f - markovKernelPow hl θ₂ f`
for ALL `θ₁, θ₂ ≥ 0` and `1 ≤ R₁ < R`! -/
theorem markovKernelPow_sub_chebRep {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R₁ R : ℝ}
    (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ∃ c' : ChebRep lam k R₁ (fun xs => markovKernelPow hl θ₁ f xs - markovKernelPow hl θ₂ f xs),
      c'.norm ≤ markovDiffChebFactor lam k R₁ R * |θ₁ - θ₂| * c.norm := by
  have hR₁0 : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR0 : 0 < R := lt_trans hR₁0 hRlt
  have hR1 : 1 < R := lt_of_le_of_lt hR₁ hRlt
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  let w : (Fin k → ℕ) → ℝ := fun ms =>
    Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ₁) - Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ₂)
  have hw : ∀ ms : Fin k → ℕ, |w ms| ≤ |θ₁ - θ₂| * ((∑ i : Fin k, ms i : ℕ) : ℝ) ^ 1 := fun ms => by
    dsimp only [w]
    rw [pow_one]
    let u : ℝ := ((∑ i : Fin k, ms i : ℕ) : ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg _
    -- Elementary bound `|e^{-u θ₁} - e^{-u θ₂}| ≤ u |θ₁ - θ₂|` for `u, θ₁, θ₂ ≥ 0`
    have hexp_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := fun a b ha hab => by
      have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
      have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      nlinarith [Real.exp_pos (-a)]
    rcases le_total θ₁ θ₂ with h12 | h21
    · have hle : Real.exp (-(u * θ₂)) ≤ Real.exp (-(u * θ₁)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [show -(u * θ₁) = -u * θ₁ by ring, show -(u * θ₂) = -u * θ₂ by ring] at hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr h12)]
      have h := hexp_lip (u * θ₁) (u * θ₂) (mul_nonneg hu hθ₁) (mul_le_mul_of_nonneg_left h12 hu)
      have h' : Real.exp (-u * θ₁) - Real.exp (-u * θ₂) ≤ u * θ₂ - u * θ₁ := by
        simpa only [neg_mul] using h
      linarith
    · have hle : Real.exp (-(u * θ₁)) ≤ Real.exp (-(u * θ₂)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [show -(u * θ₁) = -u * θ₁ by ring, show -(u * θ₂) = -u * θ₂ by ring] at hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr h21)]
      have h := hexp_lip (u * θ₂) (u * θ₁) (mul_nonneg hu hθ₂) (mul_le_mul_of_nonneg_left h21 hu)
      have h' : Real.exp (-u * θ₂) - Real.exp (-u * θ₁) ≤ u * θ₁ - u * θ₂ := by
        simpa only [neg_mul] using h
      linarith
  obtain ⟨c', hc'⟩ := spectralMult_chebRep_aux hl hR₁ hRlt c w |θ₁ - θ₂| (abs_nonneg _) 1 hw
  refine ⟨c'.congr fun xs hxs => ?_, hc'.trans_eq ?_⟩
  · -- Show `∑' ms, w ms * ... = markovKernelPow θ₁ - markovKernelPow θ₂` via `Summable.tsum_sub`!
    have hsum_θ : ∀ θ : ℝ, 0 ≤ θ → Summable (fun ms : Fin k → ℕ =>
        Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ) * qHermiteCoeff hl f ms *
          ∏ i : Fin k, orthoQHermite lam (ms i) (xs i)) := fun θ hθ => by
      have hmaj : Summable (fun ms : Fin k → ℕ =>
          c.norm * (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i)) :=
        ((summable_prod_poly_geom 1 (inv_nonneg.mpr hR0.le) hRinv_lt).congr fun ms => by
          simp only [pow_one]).mul_left _
      refine Summable.of_norm_bounded hmaj fun ms => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
      have hexp1 : Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin k, ms i)])
      have hE : (∏ i : Fin k, |orthoQHermite lam (ms i) (xs i)|) ≤
          (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
        calc ∏ i : Fin k, |orthoQHermite lam (ms i) (xs i)|
            ≤ ∏ i : Fin k, (qHermiteConst lam * ((ms i : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => orthoQHermite_abs_le hl (ms i) (hxs i)
          _ = (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hqC : |qHermiteCoeff hl f ms| ≤ c.norm * R⁻¹ ^ (∑ i : Fin k, ms i) :=
        c.orthoQHermite_inner_le hl hR1.le ms
      calc Real.exp (-((∑ i : Fin k, ms i : ℕ) : ℝ) * θ) * |qHermiteCoeff hl f ms| *
            (∏ i : Fin k, |orthoQHermite lam (ms i) (xs i)|)
          ≤ 1 * (c.norm * R⁻¹ ^ (∑ i : Fin k, ms i)) *
              ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1)) := by
            refine mul_le_mul (mul_le_mul hexp1 hqC (abs_nonneg _) zero_le_one) hE
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              (mul_nonneg zero_le_one (mul_nonneg (c.norm_nonneg hR0.le) (by positivity)))
        _ = c.norm * (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ms i : ℝ) + 1) * R⁻¹ ^ (ms i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
    unfold markovKernelPow
    rw [← (hsum_θ θ₁ hθ₁).tsum_sub (hsum_θ θ₂ hθ₂)]
    exact tsum_congr fun ms => by dsimp only [w]; ring
  · simp only [pow_one, markovDiffChebFactor]; ring

/-- Special case `θ₂ = 0`: `markovKernelPow hl θ f - f` has a `ChebRep lam k R₁` of norm `≤ C * θ * c.norm`! -/
theorem markovKernelPow_sub_self_chebRep {lam : ℝ} (hl : 0 < lam) {k : ℕ} {R₁ R : ℝ}
    (hR₁ : 1 ≤ R₁) (hRlt : R₁ < R) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : (Fin k → ℝ) → ℝ} (c : ChebRep lam k R f) :
    ∃ c' : ChebRep lam k R₁ (fun xs => markovKernelPow hl θ f xs - f xs),
      c'.norm ≤ markovDiffChebFactor lam k R₁ R * θ * c.norm := by
  obtain ⟨c', hc'⟩ := markovKernelPow_sub_chebRep hl hR₁ hRlt hθ le_rfl c
  have hR1 : 1 < R := lt_of_le_of_lt hR₁ hRlt
  refine ⟨c'.congr fun xs hxs => by rw [markovKernelPow_zero hl hR1 c hxs], ?_⟩
  simpa [sub_zero, abs_of_nonneg hθ] using hc'

end MarkovChebRep

/-! ### Section 3: Hermitian Cyclic Head Space, Exact Small-Degree Cactus Sums, 12-Cactus Cancellation at `θ = 0`, and `L²` Coercivity -/

section NativeResponseExact

/-! #### 3A. Hermitian cyclic head space `HeadIdx4 h` and `HermCyclicHead h` -/

/-- Finite set of 4-coordinate multiindices of total degree `≤ h`. -/
def headIdx4Finset (h : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.range (h + 1)).filter fun m =>
    m 0 + m 1 + m 2 + m 3 ≤ h

/-- Subtype of total-degree-`≤ h` 4-coordinate multiindices. -/
abbrev HeadIdx4 (h : ℕ) := { m : Fin 4 → ℕ // m ∈ headIdx4Finset h }

theorem mem_headIdx4Finset_iff {h : ℕ} {m : Fin 4 → ℕ} :
    m ∈ headIdx4Finset h ↔ m 0 + m 1 + m 2 + m 3 ≤ h := by
  unfold headIdx4Finset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · exact fun ⟨_, hle⟩ => hle
  · intro hle
    refine ⟨fun i => ?_, hle⟩
    fin_cases i
    · change m 0 ≤ h; omega
    · change m 1 ≤ h; omega
    · change m 2 ≤ h; omega
    · change m 3 ≤ h; omega

/-- Cyclic shift `(m₀, m₁, m₂, m₃) ↦ (m₁, m₂, m₃, m₀)` on `Fin 4 → ℕ`. -/
def cycShift4 (m : Fin 4 → ℕ) : Fin 4 → ℕ := ![m 1, m 2, m 3, m 0]

/-- Reversal `(m₀, m₁, m₂, m₃) ↦ (m₃, m₂, m₁, m₀)` on `Fin 4 → ℕ`. -/
def revShift4 (m : Fin 4 → ℕ) : Fin 4 → ℕ := ![m 3, m 2, m 1, m 0]

theorem cycShift4_mem {h : ℕ} {m : Fin 4 → ℕ} (hm : m ∈ headIdx4Finset h) :
    cycShift4 m ∈ headIdx4Finset h := by
  rw [mem_headIdx4Finset_iff] at hm ⊢
  simp only [cycShift4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  omega

theorem revShift4_mem {h : ℕ} {m : Fin 4 → ℕ} (hm : m ∈ headIdx4Finset h) :
    revShift4 m ∈ headIdx4Finset h := by
  rw [mem_headIdx4Finset_iff] at hm ⊢
  simp only [revShift4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  omega

/-- Cyclic shift equivalence on `HeadIdx4 h`. -/
def cycHead4 (h : ℕ) : HeadIdx4 h ≃ HeadIdx4 h where
  toFun m := ⟨cycShift4 m.val, cycShift4_mem m.property⟩
  invFun m := ⟨![m.val 3, m.val 0, m.val 1, m.val 2], by
    have hm := mem_headIdx4Finset_iff.mp m.property
    rw [mem_headIdx4Finset_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    omega⟩
  left_inv m := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv m := Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- Reversal involution equivalence on `HeadIdx4 h`. -/
def revHead4 (h : ℕ) : HeadIdx4 h ≃ HeadIdx4 h where
  toFun m := ⟨revShift4 m.val, revShift4_mem m.property⟩
  invFun m := ⟨revShift4 m.val, revShift4_mem m.property⟩
  left_inv m := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv m := Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- `k`-fold cyclic shift on `HeadIdx4 h` for `k : Fin 4`. -/
def cycPow4 (h : ℕ) : Fin 4 → HeadIdx4 h ≃ HeadIdx4 h
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ => cycHead4 h
  | ⟨2, _⟩ => (cycHead4 h).trans (cycHead4 h)
  | ⟨3, _⟩ => (cycHead4 h).symm

theorem cycPow4_cyc (h : ℕ) (k : Fin 4) (m : HeadIdx4 h) :
    cycPow4 h k (cycHead4 h m) = cycPow4 h (finCycNext k) m := by
  fin_cases k <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl

theorem revHead4_cycPow4 (h : ℕ) (k : Fin 4) (m : HeadIdx4 h) :
    cycPow4 h k (revHead4 h m) = revHead4 h ((cycPow4 h k).symm m) := by
  fin_cases k <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl

/-- Real inner product on complex head-profile vectors `HeadIdx4 h → ℂ`. -/
def realInner4 {h : ℕ} (u v : HeadIdx4 h → ℂ) : ℝ :=
  ∑ m : HeadIdx4 h, (conj (u m) * v m).re

/-- `L²` norm squared on complex head-profile vectors `HeadIdx4 h → ℂ`. -/
def l2NormSq4 {h : ℕ} (v : HeadIdx4 h → ℂ) : ℝ :=
  ∑ m : HeadIdx4 h, ‖v m‖ ^ 2

theorem realInner4_self {h : ℕ} (v : HeadIdx4 h → ℂ) :
    realInner4 v v = l2NormSq4 v := by
  unfold realInner4 l2NormSq4
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem realInner4_comm {h : ℕ} (u v : HeadIdx4 h → ℂ) :
    realInner4 u v = realInner4 v u := by
  unfold realInner4
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : (conj (u m) * v m).re = (conj (conj (u m) * v m)).re := (Complex.conj_re _).symm
  rw [h1, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

theorem realInner4_add_right {h : ℕ} (u v₁ v₂ : HeadIdx4 h → ℂ) :
    realInner4 u (v₁ + v₂) = realInner4 u v₁ + realInner4 u v₂ := by
  unfold realInner4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp [mul_add]

theorem realInner4_smul_right {h : ℕ} (c : ℝ) (u v : HeadIdx4 h → ℂ) :
    realInner4 u (c • v) = c * realInner4 u v := by
  unfold realInner4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by
    simp [Complex.real_smul, ← mul_assoc]; ring

theorem l2NormSq4_nonneg {h : ℕ} (v : HeadIdx4 h → ℂ) : 0 ≤ l2NormSq4 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2NormSq4_eq_zero_iff {h : ℕ} {v : HeadIdx4 h → ℂ} :
    l2NormSq4 v = 0 ↔ v = 0 := by
  unfold l2NormSq4
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h0; funext m
    have hm := h0 m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  · intro hv m _; subst hv; simp

/-- Predicate: `v : HeadIdx4 h → ℂ` is Hermitian cyclic (`v ∘ cyc = v` and `v ∘ rev = conj ∘ v`). -/
def IsHermCyclic (h : ℕ) (v : HeadIdx4 h → ℂ) : Prop :=
  (∀ m : HeadIdx4 h, v (cycHead4 h m) = v m) ∧
  (∀ m : HeadIdx4 h, v (revHead4 h m) = conj (v m))

/-- The real subspace of Hermitian cyclic head profiles of total degree `≤ h`. -/
def HermCyclicHead (h : ℕ) : Submodule ℝ (HeadIdx4 h → ℂ) where
  carrier := { v | IsHermCyclic h v }
  add_mem' := fun ⟨hc1, hr1⟩ ⟨hc2, hr2⟩ =>
    ⟨fun m => by simp [hc1 m, hc2 m], fun m => by simp [hr1 m, hr2 m]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => by simp⟩
  smul_mem' := fun c _ ⟨hc, hr⟩ =>
    ⟨fun m => by simp [hc m], fun m => by simp [hr m, Complex.real_smul]⟩

/-- Orthogonal `ℝ`-linear projection onto the Hermitian cyclic subspace `HermCyclicHead h`. -/
def hermCyclicProj (h : ℕ) : (HeadIdx4 h → ℂ) →ₗ[ℝ] (HeadIdx4 h → ℂ) where
  toFun v m :=
    ((1 / 8 : ℝ) : ℂ) *
      (∑ k : Fin 4, v (cycPow4 h k m) + ∑ k : Fin 4, conj (v (cycPow4 h k (revHead4 h m))))
  map_add' u v := by
    funext m; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    funext m
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, ← Finset.mul_sum,
      RingHom.id_apply]
    ring

theorem hermCyclicProj_mem (h : ℕ) (v : HeadIdx4 h → ℂ) :
    IsHermCyclic h (hermCyclicProj h v) := by
  constructor
  · intro m
    change ((1 / 8 : ℝ) : ℂ) * _ = ((1 / 8 : ℝ) : ℂ) * _
    congr 1; congr 1
    · refine Fintype.sum_equiv (finCycEquiv 4) _ _ fun k => ?_
      rw [cycPow4_cyc]; rfl
    · have hrev_cyc : revHead4 h (cycHead4 h m) = (cycHead4 h).symm (revHead4 h m) := by
        apply Subtype.ext; funext i; fin_cases i <;> rfl
      rw [hrev_cyc]
      refine Fintype.sum_equiv (finCycEquiv 4).symm _ _ fun k => ?_
      have hstep : cycPow4 h k ((cycHead4 h).symm (revHead4 h m)) =
          cycPow4 h ((finCycEquiv 4).symm k) (revHead4 h m) := by
        fin_cases k <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl
      rw [hstep]
  · intro m
    change ((1 / 8 : ℝ) : ℂ) * _ = conj (((1 / 8 : ℝ) : ℂ) * _)
    rw [map_mul, Complex.conj_ofReal, map_add, map_sum, map_sum]
    congr 1
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hrr : revHead4 h (revHead4 h m) = m := (revHead4 h).left_inv m
      simp [hrr]
    · refine Finset.sum_congr rfl fun k _ => (Complex.conj_conj _).symm

theorem hermCyclicProj_self_of_mem {h : ℕ} {v : HeadIdx4 h → ℂ} (hv : IsHermCyclic h v) :
    hermCyclicProj h v = v := by
  have hpow : ∀ (k : Fin 4) (m : HeadIdx4 h), v (cycPow4 h k m) = v m := by
    intro k m
    fin_cases k
    · rfl
    · exact hv.1 m
    · exact (hv.1 (cycHead4 h m)).trans (hv.1 m)
    · have h1 := hv.1 ((cycHead4 h).symm m)
      simpa using h1.symm
  funext m
  change ((1 / 8 : ℝ) : ℂ) * _ = v m
  simp_rw [hpow, hv.2]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem hermCyclicProj_idem (h : ℕ) (v : HeadIdx4 h → ℂ) :
    hermCyclicProj h (hermCyclicProj h v) = hermCyclicProj h v :=
  hermCyclicProj_self_of_mem (hermCyclicProj_mem h v)

theorem hermCyclicProj_realInner_symm (h : ℕ) (u v : HeadIdx4 h → ℂ) :
    realInner4 (hermCyclicProj h u) v = realInner4 u (hermCyclicProj h v) := by
  unfold realInner4 hermCyclicProj
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hL : (∑ m : HeadIdx4 h,
      (conj (((1 / 8 : ℝ) : ℂ) * (∑ k : Fin 4, u (cycPow4 h k m) +
        ∑ k : Fin 4, conj (u (cycPow4 h k (revHead4 h m))))) * v m).re) =
      (1 / 8 : ℝ) *
        ((∑ k : Fin 4, ∑ m : HeadIdx4 h, (conj (u (cycPow4 h k m)) * v m).re) +
         (∑ k : Fin 4, ∑ m : HeadIdx4 h, (u (cycPow4 h k (revHead4 h m)) * v m).re)) := by
    have hswap1 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (k : Fin 4) (m : HeadIdx4 h) => (conj (u (cycPow4 h k m)) * v m).re)
    have hswap2 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (k : Fin 4) (m : HeadIdx4 h) => (u (cycPow4 h k (revHead4 h m)) * v m).re)
    rw [hswap1, hswap2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_add, map_sum, map_sum]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply,
      add_mul, Finset.sum_mul, mul_assoc]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.re_sum, Complex.re_sum]
  have hR : (∑ m : HeadIdx4 h,
      (conj (u m) * (((1 / 8 : ℝ) : ℂ) * (∑ k : Fin 4, v (cycPow4 h k m) +
        ∑ k : Fin 4, conj (v (cycPow4 h k (revHead4 h m)))))).re) =
      (1 / 8 : ℝ) *
        ((∑ k : Fin 4, ∑ m : HeadIdx4 h, (conj (u m) * v (cycPow4 h k m)).re) +
         (∑ k : Fin 4, ∑ m : HeadIdx4 h, (conj (u m) * conj (v (cycPow4 h k (revHead4 h m)))).re)) := by
    have hswap1 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (k : Fin 4) (m : HeadIdx4 h) => (conj (u m) * v (cycPow4 h k m)).re)
    have hswap2 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (k : Fin 4) (m : HeadIdx4 h) => (conj (u m) * conj (v (cycPow4 h k (revHead4 h m)))).re)
    rw [hswap1, hswap2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, mul_comm (conj (u m)), mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_add, Complex.add_re, Finset.mul_sum, Finset.mul_sum,
      Complex.re_sum, Complex.re_sum]
  rw [hL, hR]
  congr 1; congr 1
  · -- Reindex `k ↦ -k` and `m ↦ (cycPow4 h k).symm m`!
    let neg4 : Fin 4 ≃ Fin 4 :=
      ⟨fun k => ⟨(4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩,
       fun k => ⟨(4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩,
       fun k => by fin_cases k <;> rfl,
       fun k => by fin_cases k <;> rfl⟩
    refine Fintype.sum_equiv neg4 _ _ fun k => ?_
    refine Fintype.sum_equiv (cycPow4 h k) _ _ fun m => ?_
    have hsym : cycPow4 h (neg4 k) (cycPow4 h k m) = m := by
      fin_cases k <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl
    rw [hsym]
  · -- Each `e_k := (revHead4 h).trans (cycPow4 h k)` is an involution!
    refine Finset.sum_congr rfl fun k _ => ?_
    let ek : HeadIdx4 h ≃ HeadIdx4 h := (revHead4 h).trans (cycPow4 h k)
    refine Fintype.sum_equiv ek _ _ fun m => ?_
    have hinv : ek (ek m) = m := by
      fin_cases k <;> apply Subtype.ext <;> funext i <;> fin_cases i <;> rfl
    change (u (ek m) * v m).re = (conj (u (ek m)) * conj (v (ek (ek m)))).re
    rw [hinv, ← map_mul, Complex.conj_re]

theorem hermCyclicProj_l2_le (h : ℕ) (v : HeadIdx4 h → ℂ) :
    l2NormSq4 (hermCyclicProj h v) ≤ l2NormSq4 v := by
  have horth : l2NormSq4 v = l2NormSq4 (hermCyclicProj h v) + l2NormSq4 (v - hermCyclicProj h v) := by
    rw [← realInner4_self, ← realInner4_self, ← realInner4_self]
    have hv : v = hermCyclicProj h v + (v - hermCyclicProj h v) := by abel
    conv_lhs => rw [hv]
    have hcross : realInner4 (hermCyclicProj h v) (v - hermCyclicProj h v) = 0 := by
      rw [hermCyclicProj_realInner_symm, map_sub, hermCyclicProj_idem, sub_self]
      unfold realInner4; simp
    rw [realInner4_add_right, realInner4_comm _ (hermCyclicProj h v), realInner4_add_right,
      realInner4_comm (hermCyclicProj h v + (v - hermCyclicProj h v)), realInner4_add_right,
      realInner4_comm (v - hermCyclicProj h v) (hermCyclicProj h v), hcross]
    ring
  linarith [l2NormSq4_nonneg (v - hermCyclicProj h v)]

/-- `hermCyclicProj` commutes with multiplication by any cyclic- and reversal-symmetric real weight `w`! -/
theorem hermCyclicProj_comm_symWeight (h : ℕ) (w : HeadIdx4 h → ℝ)
    (hw_cyc : ∀ m, w (cycHead4 h m) = w m) (hw_rev : ∀ m, w (revHead4 h m) = w m)
    (v : HeadIdx4 h → ℂ) :
    hermCyclicProj h (fun m => (w m : ℂ) * v m) = fun m => (w m : ℂ) * hermCyclicProj h v m := by
  have hw_pow : ∀ (k : Fin 4) (m : HeadIdx4 h), w (cycPow4 h k m) = w m := by
    intro k m; fin_cases k
    · rfl
    · exact hw_cyc m
    · exact (hw_cyc _).trans (hw_cyc m)
    · have := hw_cyc ((cycHead4 h).symm m); simpa using this.symm
  funext m
  change ((1 / 8 : ℝ) : ℂ) * _ = (w m : ℂ) * (((1 / 8 : ℝ) : ℂ) * _)
  simp_rw [hw_pow, hw_rev, map_mul, Complex.conj_ofReal, ← Finset.mul_sum]
  ring

/-- Orthonormal 4-variable `q`-Hermite tensor basis `e_m(x₀,x₁,x₂,x₃) = ∏_{i<4} e_{m_i}(x_i)`. -/
def orthoBasis4 (lam : ℝ) (m : Fin 4 → ℕ) (xs : Fin 4 → ℝ) : ℝ :=
  ∏ i : Fin 4, orthoQHermite lam (m i) (xs i)

theorem orthoBasis4_orthonormal {lam : ℝ} (hl : 0 < lam) (m n : Fin 4 → ℕ) :
    ∫ xs : Fin 4 → ℝ, orthoBasis4 lam m xs * orthoBasis4 lam n xs
        ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ)) =
      if m = n then 1 else 0 := by
  have hmul : (fun xs : Fin 4 → ℝ => orthoBasis4 lam m xs * orthoBasis4 lam n xs) =
      fun xs => ∏ i : Fin 4, (orthoQHermite lam (m i) (xs i) * orthoQHermite lam (n i) (xs i)) := by
    funext xs; unfold orthoBasis4; rw [Finset.prod_mul_distrib]
  rw [hmul, MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 4 => (qLaw hl : Measure ℝ))
    (f := fun i x => orthoQHermite lam (m i) x * orthoQHermite lam (n i) x)]
  simp_rw [orthoQHermite_orthog hl]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [if_neg hmn]
    have hex : ∃ i : Fin 4, m i ≠ n i := by
      by_contra hall; push_neg at hall; exact hmn (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Real head-profile function `∑_{m ∈ HeadIdx4 h} u m · e_m(xs)`. -/
def evalHead4Real (lam : ℝ) {h : ℕ} (u : HeadIdx4 h → ℝ) (xs : Fin 4 → ℝ) : ℝ :=
  ∑ m : HeadIdx4 h, u m * orthoBasis4 lam m.val xs

theorem evalHead4Real_l2_eq {lam : ℝ} (hl : 0 < lam) {h : ℕ} (u : HeadIdx4 h → ℝ) :
    ∫ xs : Fin 4 → ℝ, (evalHead4Real lam u xs) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ)) =
      ∑ m : HeadIdx4 h, (u m) ^ 2 := by
  let μ4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ)
  have hcont_b : ∀ m : Fin 4 → ℕ, ContinuousOn (orthoBasis4 lam m)
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    intro m; unfold orthoBasis4
    refine continuousOn_finset_prod Finset.univ fun i _ => ?_
    exact (orthoQHermite_continuous lam (m i)).continuousOn.comp (continuous_apply i).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hsq : (fun xs => (evalHead4Real lam u xs) ^ 2) =
      fun xs => ∑ m : HeadIdx4 h, ∑ n : HeadIdx4 h,
        (u m * u n) * (orthoBasis4 lam m.val xs * orthoBasis4 lam n.val xs) := by
    funext xs; unfold evalHead4Real
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsq, integral_finset_sum _ (fun m _ =>
    integrable_finset_sum _ fun n _ =>
      (qLaw_pi_integrable_of_continuousOn hl ((hcont_b m.val).mul (hcont_b n.val))).const_mul _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum _ (fun n _ =>
    (qLaw_pi_integrable_of_continuousOn hl ((hcont_b m.val).mul (hcont_b n.val))).const_mul _)]
  simp_rw [integral_const_mul, orthoBasis4_orthonormal hl]
  rw [Finset.sum_eq_single m]
  · simp [sq]
  · intro n _ hnm; rw [if_neg (fun heq => hnm (Subtype.ext heq.symm)), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-! #### 3B. Exact Small-Degree Cactus Sums (`k = 1, 2, 3, 4, 6`) for Odd-Vanishing Cumulants -/

/-- Total conditional cactus sum `S_cond(k, fs, x₀) = ∑_{T : RootedCactus k} nativeCactusCondFn hl c T fs x₀`. -/
def sumCactusCondFn {lam : ℝ} (hl : 0 < lam) (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    {k : ℕ} (fs : Fin k → ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ T : RootedCactus k, nativeCactusCondFn hl c T fs x₀

theorem sumCactusCondFn_zero {lam : ℝ} (hl : 0 < lam) (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (fs : Fin 0 → ℝ → ℝ) (x₀ : ℝ) :
    sumCactusCondFn hl c fs x₀ = 1 := by
  unfold sumCactusCondFn
  have huniq : (Finset.univ : Finset (RootedCactus 0)) = {.empty} := by
    ext T; cases T; simp
  rw [huniq, Finset.sum_singleton, nativeCactusCondFn]

/-- Outer-block factored formula for `sumCactusCondFn hl c fs x₀` at `k + 1`. -/
theorem sumCactusCondFn_succ_eq {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {k : ℕ} (fs : Fin (k + 1) → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sumCactusCondFn hl c fs x₀ =
      ∑ V : {V : Finset (Fin (k + 1)) // (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V},
        ∫ ys : Fin (V.1.card - 1) → ℝ,
          let xs : Fin V.1.card → ℝ := fun s =>
            if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
          c xs * ∏ s : Fin V.1.card,
            fs (outerIdx V.1 s) (xs s) *
              sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin (V.1.card - 1) => (qLaw hl : Measure ℝ)) := by
  unfold sumCactusCondFn
  rw [Fintype.sum_equiv (rootedCactusNodeEquiv k) _
    (fun p => nativeCactusCondFn hl c (.node p.1.1 p.1.2 p.2) fs x₀) (fun T => by cases T; rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun V _ => ?_
  let μ' : Measure (Fin (V.1.card - 1) → ℝ) := Measure.pi fun _ : Fin (V.1.card - 1) => (qLaw hl : Measure ℝ)
  have hint_ch : ∀ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
      Integrable (fun ys : Fin (V.1.card - 1) → ℝ =>
        let xs : Fin V.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
        c xs * ∏ s : Fin V.1.card,
          fs (outerIdx V.1 s) (xs s) *
            nativeCactusCondFn hl c (ch (finCycPrev s)) (gapSubfun V.1 fs (finCycPrev s)) (xs s)) μ' := by
    intro ch
    refine qLaw_pi_integrable_of_continuousOn hl ?_
    let Kpi := Set.pi Set.univ fun _ : Fin (V.1.card - 1) => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hxs_c : Continuous (fun ys : Fin (V.1.card - 1) → ℝ =>
        (fun s : Fin V.1.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) := by
      refine continuous_pi fun s => ?_
      by_cases hs : s.val = 0
      · simp only [hs, ↓reduceDIte]; exact continuous_const
      · simp only [hs, ↓reduceDIte]; exact continuous_apply _
    have hmaps : Set.MapsTo (fun ys : Fin (V.1.card - 1) → ℝ =>
        (fun s : Fin V.1.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩))
        Kpi (Set.pi Set.univ fun _ : Fin V.1.card => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      intro ys hys s _
      by_cases hs : s.val = 0
      · simp only [hs, ↓reduceDIte]; exact hx₀
      · simp only [hs, ↓reduceDIte]; exact hys _ (Set.mem_univ _)
    refine ((hc_cont V.1.card).comp hxs_c.continuousOn hmaps).mul
      (continuousOn_finset_prod Finset.univ fun s _ => ?_)
    have hcc : ContinuousOn (fun ys : Fin (V.1.card - 1) → ℝ =>
        if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) Kpi :=
      ((continuous_apply s).comp hxs_c).continuousOn
    have hcm : Set.MapsTo (fun ys : Fin (V.1.card - 1) → ℝ =>
        if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) Kpi
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := fun ys hys => hmaps hys s (Set.mem_univ _)
    exact ((hfs (outerIdx V.1 s)).comp hcc hcm).mul
      ((nativeCactusCondFn_continuousOn hl hc_cont _ _ (fun _ => hfs _)).comp hcc hcm)
  simp_rw [nativeCactusCondFn]
  rw [← integral_finset_sum Finset.univ (fun ch _ => hint_ch ch)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ys => ?_)
  let xs : Fin V.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
  change (∑ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
      c xs * ∏ s : Fin V.1.card,
        fs (outerIdx V.1 s) (xs s) *
          nativeCactusCondFn hl c (ch (finCycPrev s)) (gapSubfun V.1 fs (finCycPrev s)) (xs s)) =
    c xs * ∏ s : Fin V.1.card,
      fs (outerIdx V.1 s) (xs s) *
        ∑ T : RootedCactus (gapLen V.1 (finCycPrev s)),
          nativeCactusCondFn hl c T (gapSubfun V.1 fs (finCycPrev s)) (xs s)
  rw [← Finset.mul_sum]; congr 1
  have hrew : ∀ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
      (∏ s : Fin V.1.card,
        fs (outerIdx V.1 s) (xs s) *
          nativeCactusCondFn hl c (ch (finCycPrev s)) (gapSubfun V.1 fs (finCycPrev s)) (xs s)) =
      ∏ t : Fin V.1.card,
        fs (outerIdx V.1 (finCycNext t)) (xs (finCycNext t)) *
          nativeCactusCondFn hl c (ch t) (gapSubfun V.1 fs t) (xs (finCycNext t)) := by
    intro ch
    refine Fintype.prod_equiv (finCycEquiv V.1.card).symm _ _ fun s => ?_
    simp [finCycEquiv, finCycNext_finCycPrev]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun t T =>
    fs (outerIdx V.1 (finCycNext t)) (xs (finCycNext t)) *
      nativeCactusCondFn hl c T (gapSubfun V.1 fs t) (xs (finCycNext t)))]
  refine Fintype.prod_equiv (finCycEquiv V.1.card) _ _ fun t => ?_
  rw [← Finset.mul_sum]
  dsimp only [finCycEquiv, Equiv.coe_fn_mk]
  rw [finCycPrev_finCycNext]

/-- Outer-block factored formula for `∑ T : RootedCactus (k + 1), nativeCactusVal hl c T fs`. -/
theorem sum_nativeCactusVal_succ_eq {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {k : ℕ} (fs : Fin (k + 1) → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ T : RootedCactus (k + 1), nativeCactusVal hl c T fs) =
      ∑ V : {V : Finset (Fin (k + 1)) // (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V},
        ∫ xs : Fin V.1.card → ℝ,
          c xs * ∏ s : Fin V.1.card,
            fs (outerIdx V.1 s) (xs s) *
              sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V.1.card => (qLaw hl : Measure ℝ)) := by
  rw [Fintype.sum_equiv (rootedCactusNodeEquiv k) _
    (fun p => nativeCactusVal hl c (.node p.1.1 p.1.2 p.2) fs) (fun T => by cases T; rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp_rw [nativeCactusVal_node_eq_pi_integral hl hc_cont V.1 V.2 _ fs hfs]
  let μV : Measure (Fin V.1.card → ℝ) := Measure.pi fun _ : Fin V.1.card => (qLaw hl : Measure ℝ)
  have hint_ch : ∀ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
      Integrable (fun xs : Fin V.1.card → ℝ =>
        c xs * ∏ s : Fin V.1.card,
          fs (outerIdx V.1 s) (xs s) *
            nativeCactusCondFn hl c (ch (finCycPrev s)) (gapSubfun V.1 fs (finCycPrev s)) (xs s)) μV := by
    intro ch
    refine qLaw_pi_integrable_of_continuousOn hl ((hc_cont V.1.card).mul
      (continuousOn_finset_prod Finset.univ fun s _ => ?_))
    let Kpi := Set.pi Set.univ fun _ : Fin V.1.card => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    have hmaps : Set.MapsTo (fun xs : Fin V.1.card → ℝ => xs s) Kpi
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := fun xs hxs => hxs s (Set.mem_univ _)
    exact ((hfs (outerIdx V.1 s)).comp (continuous_apply s).continuousOn hmaps).mul
      ((nativeCactusCondFn_continuousOn hl hc_cont _ _ (fun _ => hfs _)).comp
        (continuous_apply s).continuousOn hmaps)
  rw [← integral_finset_sum Finset.univ (fun ch _ => hint_ch ch)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xs => ?_)
  dsimp only
  rw [← Finset.mul_sum]; congr 1
  have hrew : ∀ ch : (∀ t : Fin V.1.card, RootedCactus (gapLen V.1 t)),
      (∏ s : Fin V.1.card,
        fs (outerIdx V.1 s) (xs s) *
          nativeCactusCondFn hl c (ch (finCycPrev s)) (gapSubfun V.1 fs (finCycPrev s)) (xs s)) =
      ∏ t : Fin V.1.card,
        fs (outerIdx V.1 (finCycNext t)) (xs (finCycNext t)) *
          nativeCactusCondFn hl c (ch t) (gapSubfun V.1 fs t) (xs (finCycNext t)) := by
    intro ch
    refine Fintype.prod_equiv (finCycEquiv V.1.card).symm _ _ fun s => ?_
    simp [finCycEquiv, finCycNext_finCycPrev]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun t T =>
    fs (outerIdx V.1 (finCycNext t)) (xs (finCycNext t)) *
      nativeCactusCondFn hl c T (gapSubfun V.1 fs t) (xs (finCycNext t)))]
  refine Fintype.prod_equiv (finCycEquiv V.1.card) _ _ fun t => ?_
  rw [← Finset.mul_sum]
  dsimp only [finCycEquiv, Equiv.coe_fn_mk]
  rw [finCycPrev_finCycNext]; rfl

/-- Computable sorted list of elements of `V : Finset (Fin k)`, enabling `decide` on `outerIdx` and `gapLen`. -/
private def sortedElems {k : ℕ} (V : Finset (Fin k)) : List (Fin k) :=
  (List.finRange k).filter (fun x => decide (x ∈ V))

private theorem sortedElems_nodup {k : ℕ} (V : Finset (Fin k)) : (sortedElems V).Nodup :=
  (List.nodup_finRange k).filter _

private theorem sortedElems_pairwise_lt {k : ℕ} (V : Finset (Fin k)) :
    (sortedElems V).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange k).filter _

private theorem mem_sortedElems {k : ℕ} (V : Finset (Fin k)) (x : Fin k) :
    x ∈ sortedElems V ↔ x ∈ V := by
  simp [sortedElems]

private theorem sortedElems_length {k : ℕ} (V : Finset (Fin k)) :
    (sortedElems V).length = V.card := by
  have h1 : (sortedElems V).toFinset = V := by
    ext x; simp [mem_sortedElems]
  calc (sortedElems V).length = (sortedElems V).toFinset.card :=
        (List.toFinset_card_of_nodup (sortedElems_nodup V)).symm
    _ = V.card := by rw [h1]

private theorem outerIdx_eq_sortedElems {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    outerIdx V s = (sortedElems V).get (s.cast (sortedElems_length V).symm) := by
  let f : Fin V.card ↪o Fin k :=
    OrderEmbedding.ofStrictMono (fun t => (sortedElems V).get (t.cast (sortedElems_length V).symm))
      (fun a b hab => List.pairwise_iff_get.mp (sortedElems_pairwise_lt V) _ _ hab)
  have hf_mem : ∀ t, f t ∈ V := fun t => (mem_sortedElems V _).mp (List.get_mem _ _)
  let g : Fin V.card ↪o Fin k := OrderEmbedding.ofStrictMono (outerIdx V) (outerIdx_strictMono V)
  have hg_mem : ∀ t, g t ∈ V := fun t => outerIdx_mem V t
  have h1 := Finset.orderEmbOfFin_unique rfl hf_mem f.strictMono
  have h2 := Finset.orderEmbOfFin_unique rfl hg_mem g.strictMono
  have h3 : (⇑g : Fin V.card → Fin k) = ⇑f := h2.trans h1.symm
  exact congrFun h3 s

private def compGapLen {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) : ℕ :=
  let L := sortedElems V
  have hL : L.length = V.card := sortedElems_length V
  let st := (L.get (s.cast hL.symm)).val
  let en := if h : s.val + 1 < V.card then (L.get ⟨s.val + 1, by omega⟩).val else k
  en - st - 1

private theorem gapLen_eq_compGapLen {k : ℕ} (V : Finset (Fin k)) (s : Fin V.card) :
    gapLen V s = compGapLen V s := by
  unfold gapLen gapStart gapEnd compGapLen
  simp only [outerIdx_eq_sortedElems]
  rfl

private theorem gapSubfun_apply_eq {k : ℕ} (V : Finset (Fin k)) (fs : Fin k → ℝ → ℝ)
    (t : Fin V.card) (i : Fin (gapLen V t)) (j : Fin k)
    (hj : ((sortedElems V).get (t.cast (sortedElems_length V).symm)).val + 1 + i.val = j.val) :
    gapSubfun V fs t i = fs j := by
  unfold gapSubfun gapStart
  congr 1; apply Fin.ext
  change (outerIdx V t).val + 1 + i.val = j.val
  rw [outerIdx_eq_sortedElems]; exact hj

/-- Helper: evaluate a `Measure.pi` integral on `Fin 1 → ℝ` as a 1-variable `qLaw` integral. -/
private theorem pi_integral_fin1 {lam : ℝ} (hl : 0 < lam) {f : (Fin 1 → ℝ) → ℝ} :
    (∫ xs : Fin 1 → ℝ, f xs ∂(Measure.pi fun _ : Fin 1 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, f (fun _ => x₀) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => μ) (0 : Fin 1)
  have h1 := hmp.integral_comp' (g := fun x₀ : ℝ => f (fun _ => x₀))
  have hrew : (fun xs : Fin 1 → ℝ => f (fun _ : Fin 1 => e xs)) = f := by
    funext xs; congr 1; funext i; fin_cases i; rfl
  simpa only [hrew] using h1

/-- Helper: evaluate a `Measure.pi` integral on `Fin n → ℝ` (`n = 1`) as a 1-variable `qLaw` integral. -/
private theorem pi_integral_card_one {lam : ℝ} (hl : 0 < lam) {n : ℕ} (hn : n = 1)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ xs : Fin n → ℝ, f xs ∂(Measure.pi fun _ : Fin n => (qLaw hl : Measure ℝ))) =
      ∫ y, f (fun _ => y) ∂(qLaw hl : Measure ℝ) := by
  subst hn; exact pi_integral_fin1 hl

theorem sumCactusCondFn_one {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 1 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sumCactusCondFn hl c fs x₀ = 0 := by
  rw [sumCactusCondFn_succ_eq hl hc_cont fs hfs hx₀]
  refine Finset.sum_eq_zero fun V _ => ?_
  have hcard : V.1.card = 1 := by
    have h1 : 1 ≤ V.1.card := Finset.card_pos.mpr ⟨_, V.2⟩
    have h2 : V.1.card ≤ 1 := by simpa using Finset.card_le_univ V.1
    omega
  have hodd : Odd V.1.card := by rw [hcard]; decide
  simp_rw [hc_odd V.1.card hodd, zero_mul, integral_zero]

theorem sumCactusCondFn_two {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 2 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sumCactusCondFn hl c fs x₀ =
      fs 0 x₀ * ∫ y, c ![x₀, y] * fs 1 y ∂(qLaw hl : Measure ℝ) := by
  rw [sumCactusCondFn_succ_eq hl hc_cont fs hfs hx₀]
  let Vfull : {V : Finset (Fin 2) // (⟨0, Nat.succ_pos 1⟩ : Fin 2) ∈ V} := ⟨Finset.univ, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single Vfull]
  · -- Evaluate the `V = {0, 1}` term (`V.card = 2`, `V.card - 1 = 1`)
    have hcard : Vfull.1.card = 2 := by simp only [Vfull]; decide
    have h01 : outerIdx Vfull.1 ⟨0, by simp only [Vfull]; decide⟩ = 0 := by
      rw [outerIdx_eq_sortedElems]; simp only [Vfull]; decide
    have h11 : outerIdx Vfull.1 ⟨1, by simp only [Vfull]; decide⟩ = 1 := by
      rw [outerIdx_eq_sortedElems]; simp only [Vfull]; decide
    have hgl0 : gapLen Vfull.1 ⟨0, by simp only [Vfull]; decide⟩ = 0 := by
      rw [gapLen_eq_compGapLen]; simp only [Vfull]; decide
    have hgl1 : gapLen Vfull.1 ⟨1, by simp only [Vfull]; decide⟩ = 0 := by
      rw [gapLen_eq_compGapLen]; simp only [Vfull]; decide
    rw [pi_integral_card_one hl (show Vfull.1.card - 1 = 1 by rw [hcard])]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hprod2 : ∀ f : Fin Vfull.1.card → ℝ,
        (∏ s : Fin Vfull.1.card, f s) =
          f ⟨0, by simp only [Vfull]; decide⟩ * f ⟨1, by simp only [Vfull]; decide⟩ := fun f => by
      rw [Fintype.prod_equiv (finCongr hcard) _ (fun i : Fin 2 => f (i.cast hcard.symm)) (fun s => by simp [finCongr])]
      rw [Fin.prod_univ_two]; rfl
    dsimp only
    rw [hprod2]
    have hxs_eq : (fun s : Fin Vfull.1.card => if hs : s.val = 0 then x₀ else y) =
        fun s => ![x₀, y] (s.cast hcard) := by
      funext s; have h01' : s.val = 0 ∨ s.val = 1 := by have := s.isLt; omega
      rcases h01' with h0 | h1
      · have hs : s = ⟨0, by simp only [Vfull]; decide⟩ := Fin.ext h0; subst hs; rfl
      · have hs : s = ⟨1, by simp only [Vfull]; decide⟩ := Fin.ext h1; subst hs; rfl
    have hc_eq : c (fun s : Fin Vfull.1.card => if hs : s.val = 0 then x₀ else y) = c ![x₀, y] := by
      have hcast : ∀ {n : ℕ} (hn : n = 2) (xs : Fin n → ℝ),
          (∀ s : Fin n, xs s = ![x₀, y] (s.cast hn)) → c xs = c ![x₀, y] := by
        intro n hn; subst hn; intro xs hxs; congr 1; funext s; exact hxs s
      exact hcast hcard _ (fun s => congrFun hxs_eq s)
    have hgap0 : sumCactusCondFn hl c (gapSubfun Vfull.1 fs (finCycPrev ⟨0, by simp only [Vfull]; decide⟩)) x₀ = 1 := by
      have hpr : finCycPrev (⟨0, by simp only [Vfull]; decide⟩ : Fin Vfull.1.card) = ⟨1, by simp only [Vfull]; decide⟩ := by
        apply Fin.ext; simp [finCycPrev, hcard]
      rw [hpr]
      have hgen : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ) (z : ℝ), sumCactusCondFn hl c gs z = 1 := by
        intro r hr; subst hr; exact fun gs z => sumCactusCondFn_zero hl c gs z
      exact hgen hgl1 _ _
    have hgap1 : sumCactusCondFn hl c (gapSubfun Vfull.1 fs (finCycPrev ⟨1, by simp only [Vfull]; decide⟩)) y = 1 := by
      have hpr : finCycPrev (⟨1, by simp only [Vfull]; decide⟩ : Fin Vfull.1.card) = ⟨0, by simp only [Vfull]; decide⟩ := by
        apply Fin.ext; simp [finCycPrev]
      rw [hpr]
      have hgen : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ) (z : ℝ), sumCactusCondFn hl c gs z = 1 := by
        intro r hr; subst hr; exact fun gs z => sumCactusCondFn_zero hl c gs z
      exact hgen hgl0 _ _
    simp only [↓reduceDIte, Nat.one_ne_zero]
    rw [hc_eq, h01, h11, hgap0, hgap1]; ring
  · intro V _ hne
    have hcard : V.1.card = 1 := by
      have h1 : 1 ≤ V.1.card := Finset.card_pos.mpr ⟨_, V.2⟩
      have hlt : V.1.card < 2 := by
        by_contra hge; push_neg at hge
        have heq : V.1 = Finset.univ := Finset.eq_univ_of_card V.1 (by simpa using le_antisymm (by simpa using Finset.card_le_univ V.1) hge)
        exact hne (Subtype.ext heq)
      omega
    have hodd : Odd V.1.card := by rw [hcard]; decide
    simp_rw [hc_odd V.1.card hodd, zero_mul, integral_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sumCactusCondFn_three {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 3 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sumCactusCondFn hl c fs x₀ = 0 := by
  rw [sumCactusCondFn_succ_eq hl hc_cont fs hfs hx₀]
  refine Finset.sum_eq_zero fun V _ => ?_
  have hvan : Odd V.1.card ∨ ∃ s : Fin V.1.card, gapLen V.1 (finCycPrev s) = 1 := by
    simp only [gapLen_eq_compGapLen]; revert V; decide
  rcases hvan with hodd | ⟨s₀, hs₀⟩
  · simp_rw [hc_odd V.1.card hodd, zero_mul, integral_zero]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [qLaw_pi_ae_mem_Icc hl (V.1.card - 1)] with ys hys
    let xs : Fin V.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
    have hxs_I : xs s₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      dsimp only [xs]; split_ifs
      · exact hx₀
      · exact hys _
    have hz : sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s₀)) (xs s₀) = 0 := by
      have hgen : ∀ {r : ℕ} (hr : r = 1) (gs : Fin r → ℝ → ℝ)
          (hgs : ∀ i, ContinuousOn (gs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
          (z : ℝ), z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
          sumCactusCondFn hl c gs z = 0 := by
        intro r hr; subst hr; exact fun gs hgs z hz => sumCactusCondFn_one hl hc_cont hc_odd gs hgs hz
      exact hgen hs₀ _ (fun _ => hfs _) (xs s₀) hxs_I
    have hprod0 : (∏ s : Fin V.1.card, fs (outerIdx V.1 s) (xs s) *
        sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s)) (xs s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hz, mul_zero])
    change c xs * _ = 0
    rw [hprod0, mul_zero]

/-- Helper: continuity of `(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (x₀, ·)`. -/
private theorem continuous_piFinSuccAbove_symm_const {n : ℕ} (x₀ : ℝ) :
    Continuous (fun ys : Fin n → ℝ =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x₀, ys)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [MeasurableEquiv.piFinSuccAbove] using (continuous_const : Continuous fun _ : Fin n → ℝ => x₀)
  · simpa [MeasurableEquiv.piFinSuccAbove] using (continuous_apply j : Continuous fun ys : Fin n → ℝ => ys j)

/-- Helper: evaluate a `Measure.pi` integral on `Fin 2 → ℝ` as an iterated 2-variable `qLaw` integral. -/
private theorem pi_integral_fin2 {lam : ℝ} (hl : 0 < lam) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 2 → ℝ, f xs ∂(Measure.pi fun _ : Fin 2 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, f ![x₀, x₁] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × (Fin 1 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 1 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 1 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
  change (∫ ys : Fin 1 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 1 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin1 hl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Helper: evaluate a `Measure.pi` integral on `Fin 3 → ℝ` as an iterated 3-variable `qLaw` integral. -/
private theorem pi_integral_fin3 {lam : ℝ} (hl : 0 < lam) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 3 → ℝ, f xs ∂(Measure.pi fun _ : Fin 3 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, f ![x₀, x₁, x₂] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf2 : ContinuousOn (fun ys : Fin 2 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
  change (∫ ys : Fin 2 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 2 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin2 hl hf2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Helper: evaluate a `Measure.pi` integral on `Fin 4 → ℝ` as an iterated 4-variable `qLaw` integral. -/
private theorem pi_integral_fin4 {lam : ℝ} (hl : 0 < lam) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 4 → ℝ, f xs ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, f ![x₀, x₁, x₂, x₃]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 4 → ℝ) ≃ᵐ (ℝ × (Fin 3 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hf3 : ContinuousOn (fun ys : Fin 3 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
  change (∫ ys : Fin 3 → ℝ, f (e.symm (x₀, ys)) ∂(Measure.pi fun _ : Fin 3 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin3 hl hf3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_)))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Helper: evaluate a `Measure.pi` integral on `Fin 6 → ℝ` as an iterated 6-variable `qLaw` integral. -/
private theorem pi_integral_fin6 {lam : ℝ} (hl : 0 < lam) {f : (Fin 6 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∫ xs : Fin 6 → ℝ, f xs ∂(Measure.pi fun _ : Fin 6 => (qLaw hl : Measure ℝ))) =
      ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅, f ![x₀, x₁, x₂, x₃, x₄, x₅]
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let e : (Fin 6 → ℝ) ≃ᵐ (ℝ × (Fin 5 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) 0
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 6 => μ) 0
  have hint := qLaw_pi_integrable_of_continuousOn hl hf
  have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin 5 → ℝ) => f (e.symm p))
  simp only [e, MeasurableEquiv.symm_apply_apply] at h1
  have hcomp : (fun p : ℝ × (Fin 5 → ℝ) => f (e.symm p)) ∘ e = f :=
    funext fun x => congrArg f (e.symm_apply_apply x)
  rw [h1, MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp (by rwa [hcomp]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  let e5 : (Fin 5 → ℝ) ≃ᵐ (ℝ × (Fin 4 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0
  have hmp5 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 5 => μ) 0
  have hf5 : ContinuousOn (fun ys : Fin 5 → ℝ => f (e.symm (x₀, ys)))
      (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf.comp (continuous_piFinSuccAbove_symm_const x₀).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx₀
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 3 (Set.mem_univ _)
    · simpa [e, MeasurableEquiv.piFinSuccAbove] using hys 4 (Set.mem_univ _)
  have hint5 := qLaw_pi_integrable_of_continuousOn hl hf5
  have h5 := hmp5.integral_comp' (g := fun p : ℝ × (Fin 4 → ℝ) => f (e.symm (x₀, e5.symm p)))
  simp only [e5, MeasurableEquiv.symm_apply_apply] at h5
  have hcomp5 : (fun p : ℝ × (Fin 4 → ℝ) => f (e.symm (x₀, e5.symm p))) ∘ e5 =
      fun ys : Fin 5 → ℝ => f (e.symm (x₀, ys)) :=
    funext fun ys => congrArg (fun z => f (e.symm (x₀, z))) (e5.symm_apply_apply ys)
  rw [h5, MeasureTheory.integral_prod _ ((hmp5.integrable_comp_emb e5.measurableEmbedding).mp (by rwa [hcomp5]))]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₁ hx₁
  have hf4 : ContinuousOn (fun ys : Fin 4 → ℝ => f (e.symm (x₀, e5.symm (x₁, ys))))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    refine hf5.comp (continuous_piFinSuccAbove_symm_const x₁).continuousOn fun ys hys i _ => ?_
    fin_cases i
    · simpa [e5, MeasurableEquiv.piFinSuccAbove] using hx₁
    · simpa [e5, MeasurableEquiv.piFinSuccAbove] using hys 0 (Set.mem_univ _)
    · simpa [e5, MeasurableEquiv.piFinSuccAbove] using hys 1 (Set.mem_univ _)
    · simpa [e5, MeasurableEquiv.piFinSuccAbove] using hys 2 (Set.mem_univ _)
    · simpa [e5, MeasurableEquiv.piFinSuccAbove] using hys 3 (Set.mem_univ _)
  change (∫ ys : Fin 4 → ℝ, f (e.symm (x₀, e5.symm (x₁, ys))) ∂(Measure.pi fun _ : Fin 4 => (qLaw hl : Measure ℝ))) = _
  rw [pi_integral_fin4 hl hf4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x₃ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x₄ =>
        integral_congr_ae (Filter.Eventually.of_forall fun x₅ => ?_))))
  dsimp only; congr 1; funext i; fin_cases i <;> rfl

/-- Exact 1-term formula for `∑ T : RootedCactus 2, nativeCactusVal hl c T fs`. -/
theorem sum_nativeCactusVal_two {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 2 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ T : RootedCactus 2, nativeCactusVal hl c T fs) =
      ∫ x₀, ∫ x₁, c ![x₀, x₁] * fs 0 x₀ * fs 1 x₁
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  have h1 : (∑ T : RootedCactus 2, nativeCactusVal hl c T fs) =
      ∫ x₀, sumCactusCondFn hl c fs x₀ ∂(qLaw hl : Measure ℝ) := by
    unfold nativeCactusVal sumCactusCondFn
    rw [integral_finset_sum Finset.univ (fun T _ =>
      qLaw_integrable_of_continuousOn hl (nativeCactusCondFn_continuousOn hl hc_cont T fs hfs))]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  rw [sumCactusCondFn_two hl hc_cont hc_odd fs hfs hx₀, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ => by ring)

/-- Exact 3-term formula for `sumCactusCondFn hl c fs x₀` at `k = 4` (surviving outer blocks
`{0,1,2,3}`, `{0,1}`, `{0,3}`). -/
theorem sumCactusCondFn_four {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 4 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sumCactusCondFn hl c fs x₀ =
      (fs 0 x₀ * ∫ x₁, ∫ x₂, ∫ x₃, c ![x₀, x₁, x₂, x₃] * fs 1 x₁ * fs 2 x₂ * fs 3 x₃
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      (fs 0 x₀ * fs 2 x₀ * (∫ x₁, c ![x₀, x₁] * fs 1 x₁ ∂(qLaw hl : Measure ℝ)) *
          (∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂(qLaw hl : Measure ℝ))) +
      (fs 0 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ * fs 1 x₃ *
          (∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂(qLaw hl : Measure ℝ)) ∂(qLaw hl : Measure ℝ)) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  rw [sumCactusCondFn_succ_eq hl hc_cont fs hfs hx₀]
  let V0123 : {V : Finset (Fin 4) // (⟨0, Nat.succ_pos 3⟩ : Fin 4) ∈ V} := ⟨{0, 1, 2, 3}, by decide⟩
  let V01 : {V : Finset (Fin 4) // (⟨0, Nat.succ_pos 3⟩ : Fin 4) ∈ V} := ⟨{0, 1}, by decide⟩
  let V03 : {V : Finset (Fin 4) // (⟨0, Nat.succ_pos 3⟩ : Fin 4) ∈ V} := ⟨{0, 3}, by decide⟩
  let S : Finset {V : Finset (Fin 4) // (⟨0, Nat.succ_pos 3⟩ : Fin 4) ∈ V} := {V0123, V01, V03}
  have hsub : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · -- Expand the 3-element sum `{V0123, V01, V03}`
    have hnot1 : V0123 ∉ ({V01, V03} : Finset _) := by simp only [V0123, V01, V03]; decide
    have hne3 : V01 ≠ V03 := by simp only [V01, V03]; decide
    have hS_sum : ∀ F : {V : Finset (Fin 4) // (⟨0, Nat.succ_pos 3⟩ : Fin 4) ∈ V} → ℝ,
        (∑ V ∈ S, F V) = F V0123 + F V01 + F V03 := fun F => by
      simp only [S, Finset.sum_insert hnot1, Finset.sum_pair hne3]
      ring
    rw [hS_sum]
    congr 1; congr 1
    · -- Term 1: `V0123 = {0, 1, 2, 3}` (`card = 4`, `card - 1 = 3`, all gaps 0)
      have hcard : V0123.1.card = 4 := by simp only [V0123]; decide
      have hm : V0123.1.card - 1 = 3 := by simp only [V0123]; decide
      have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (V0123.1.card - 1) => μ) (finCongr hm.symm)
      have h1 := hmp.integral_comp' (g := fun ys : Fin (V0123.1.card - 1) → ℝ =>
        let xs : Fin V0123.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
        c xs * ∏ s : Fin V0123.1.card,
          fs (outerIdx V0123.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V0123.1 fs (finCycPrev s)) (xs s))
      change (∫ ys : Fin (V0123.1.card - 1) → ℝ,
        let xs : Fin V0123.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
        c xs * ∏ s : Fin V0123.1.card,
          fs (outerIdx V0123.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V0123.1 fs (finCycPrev s)) (xs s)
        ∂(Measure.pi fun _ : Fin (V0123.1.card - 1) => μ)) = _
      rw [← h1]
      have hrew_fn : ∀ ys : Fin 3 → ℝ,
          (let xs : Fin V0123.1.card → ℝ := fun s =>
              if hs : s.val = 0 then x₀ else (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm.symm) ys) ⟨s.val - 1, by omega⟩;
            c xs * ∏ s : Fin V0123.1.card,
              fs (outerIdx V0123.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V0123.1 fs (finCycPrev s)) (xs s)) =
          fs 0 x₀ * (c ![x₀, ys 0, ys 1, ys 2] * fs 1 (ys 0) * fs 2 (ys 1) * fs 3 (ys 2)) := by
        intro ys
        have hgl : ∀ s : Fin V0123.1.card, gapLen V0123.1 (finCycPrev s) = 0 := by
          simp only [gapLen_eq_compGapLen, V0123]; decide
        have hsum0 : ∀ (s : Fin V0123.1.card) (z : ℝ),
            sumCactusCondFn hl c (gapSubfun V0123.1 fs (finCycPrev s)) z = 1 := fun s z => by
          have hgen : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ), sumCactusCondFn hl c gs z = 1 := by
            intro r hr; subst hr; exact fun gs => sumCactusCondFn_zero hl c gs z
          exact hgen (hgl s) _
        have hxs_eq : ∀ s : Fin V0123.1.card,
            (if hs : s.val = 0 then x₀ else (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm.symm) ys) ⟨s.val - 1, by omega⟩) =
            ![x₀, ys 0, ys 1, ys 2] (s.cast hcard) := fun s => by
          fin_cases s <;> rfl
        have hc_eq : c (fun s : Fin V0123.1.card =>
            if hs : s.val = 0 then x₀ else (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hm.symm) ys) ⟨s.val - 1, by omega⟩) =
            c ![x₀, ys 0, ys 1, ys 2] := by
          have hgen : ∀ {n : ℕ} (hn : n = 4) (xs : Fin n → ℝ),
              (∀ s, xs s = ![x₀, ys 0, ys 1, ys 2] (s.cast hn)) → c xs = c ![x₀, ys 0, ys 1, ys 2] := by
            intro n hn; subst hn; intro xs hxs; congr 1; funext s; exact hxs s
          exact hgen hcard _ hxs_eq
        dsimp only
        rw [hc_eq]
        simp_rw [hsum0, mul_one, hxs_eq]
        have ho : ∀ s : Fin V0123.1.card, (outerIdx V0123.1 s).val = s.val := by
          simp only [outerIdx_eq_sortedElems, V0123]; decide
        rw [Fintype.prod_equiv (finCongr hcard) _ (fun i : Fin 4 => fs i (![x₀, ys 0, ys 1, ys 2] i)) (fun s => by
          congr 1; exact Fin.ext (ho s))]
        rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      simp_rw [hrew_fn, integral_const_mul]
      congr 1
      have hcont3 : ContinuousOn (fun ys : Fin 3 → ℝ =>
          c ![x₀, ys 0, ys 1, ys 2] * fs 1 (ys 0) * fs 2 (ys 1) * fs 3 (ys 2))
          (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
        let K3 := Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
        have hvec_c : Continuous (fun ys : Fin 3 → ℝ => (![x₀, ys 0, ys 1, ys 2] : Fin 4 → ℝ)) := by
          refine continuous_pi fun i => ?_; fin_cases i
          · exact continuous_const
          · exact continuous_apply 0
          · exact continuous_apply 1
          · exact continuous_apply 2
        have hvec_m : Set.MapsTo (fun ys : Fin 3 → ℝ => (![x₀, ys 0, ys 1, ys 2] : Fin 4 → ℝ)) K3
            (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
          intro ys hys i _; fin_cases i
          · exact hx₀
          · exact hys 0 (Set.mem_univ _)
          · exact hys 1 (Set.mem_univ _)
          · exact hys 2 (Set.mem_univ _)
        exact ((((hc_cont 4).comp hvec_c.continuousOn hvec_m).mul
          ((hfs 1).comp (continuous_apply 0).continuousOn fun ys hys => hys 0 (Set.mem_univ _))).mul
          ((hfs 2).comp (continuous_apply 1).continuousOn fun ys hys => hys 1 (Set.mem_univ _))).mul
          ((hfs 3).comp (continuous_apply 2).continuousOn fun ys hys => hys 2 (Set.mem_univ _))
      rw [pi_integral_fin3 hl hcont3]
      rfl
    · -- Term 2: `V01 = {0, 1}` (`card = 2`, `gap 0 = 0`, `gap 1 = {2, 3}` of length 2 pinned at `s = 0` = `x₀`)
      have hcard : V01.1.card = 2 := by simp only [V01]; decide
      rw [pi_integral_card_one hl (show V01.1.card - 1 = 1 by rw [hcard])]
      have hrew : ∀ y : ℝ,
          (let xs : Fin V01.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else y;
            c xs * ∏ s : Fin V01.1.card,
              fs (outerIdx V01.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev s)) (xs s)) =
          (fs 0 x₀ * fs 2 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂μ) * (c ![x₀, y] * fs 1 y) := by
        intro y
        have hgl0 : gapLen V01.1 (finCycPrev ⟨1, by simp only [V01]; decide⟩) = 0 := by
          rw [gapLen_eq_compGapLen]; simp only [V01]; decide
        have hgl1 : gapLen V01.1 (finCycPrev ⟨0, by simp only [V01]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V01]; decide
        have hc_eq : c (fun s : Fin V01.1.card => if hs : s.val = 0 then x₀ else y) = c ![x₀, y] := by
          have hgen : ∀ {n : ℕ} (hn : n = 2) (xs : Fin n → ℝ),
              (∀ s, xs s = ![x₀, y] (s.cast hn)) → c xs = c ![x₀, y] := by
            intro n hn; subst hn; intro xs hxs; congr 1; funext s; exact hxs s
          exact hgen hcard _ (fun s => by fin_cases s <;> rfl)
        have hg_s1 : sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev ⟨1, by simp only [V01]; decide⟩)) y = 1 := by
          have hgen : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ), sumCactusCondFn hl c gs y = 1 := by
            intro r hr; subst hr; exact fun gs => sumCactusCondFn_zero hl c gs y
          exact hgen hgl0 _
        have hg_s0 : sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev ⟨0, by simp only [V01]; decide⟩)) x₀ =
            fs 2 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂μ := by
          have hgen : ∀ {r : ℕ} (hr : r = 2) (gs : Fin r → ℝ → ℝ),
              (∀ i : Fin r, gs i = ![fs 2, fs 3] (i.cast hr)) →
              sumCactusCondFn hl c gs x₀ = fs 2 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂μ := by
            intro r hr; subst hr; intro gs hgs
            have hfun : gs = ![fs 2, fs 3] := funext hgs
            rw [hfun, sumCactusCondFn_two hl hc_cont hc_odd ![fs 2, fs 3]
              (fun i => by fin_cases i <;> exact hfs _) hx₀]
            rfl
          exact hgen hgl1 _ (fun i => by
            have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
            rcases h01' with h0 | h1
            · rw [show (![fs 2, fs 3] (i.cast hgl1)) = fs 2 by
                change ![fs 2, fs 3] ⟨i.val, _⟩ = _; simp [h0]]
              refine gapSubfun_apply_eq V01.1 fs _ i 2 ?_
              rw [h0]; simp only [V01]; decide
            · rw [show (![fs 2, fs 3] (i.cast hgl1)) = fs 3 by
                change ![fs 2, fs 3] ⟨i.val, _⟩ = _; simp [h1]]
              refine gapSubfun_apply_eq V01.1 fs _ i 3 ?_
              rw [h1]; simp only [V01]; decide)
        dsimp only
        rw [hc_eq]
        have hp2 : (∏ s : Fin V01.1.card,
            fs (outerIdx V01.1 s) (if hs : s.val = 0 then x₀ else y) *
              sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev s)) (if hs : s.val = 0 then x₀ else y)) =
            (fs 0 x₀ * (fs 2 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂μ)) * (fs 1 y * 1) := by
          rw [Fintype.prod_equiv (finCongr hcard) _ (fun i : Fin 2 =>
              fs (outerIdx V01.1 (i.cast hcard.symm)) (if hs : (i.cast hcard.symm).val = 0 then x₀ else y) *
                sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev (i.cast hcard.symm)))
                  (if hs : (i.cast hcard.symm).val = 0 then x₀ else y)) (fun s => by simp [finCongr])]
          rw [Fin.prod_univ_two]
          change (fs (outerIdx V01.1 ⟨0, _⟩) x₀ * sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev ⟨0, _⟩)) x₀) *
              (fs (outerIdx V01.1 ⟨1, _⟩) y * sumCactusCondFn hl c (gapSubfun V01.1 fs (finCycPrev ⟨1, _⟩)) y) = _
          rw [show outerIdx V01.1 ⟨0, by simp only [V01]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V01]; decide,
            show outerIdx V01.1 ⟨1, by simp only [V01]; decide⟩ = 1 by rw [outerIdx_eq_sortedElems]; simp only [V01]; decide,
            hg_s0, hg_s1]
        rw [hp2]; ring
      simp_rw [hrew, integral_const_mul]; ring
    · -- Term 3: `V03 = {0, 3}` (`card = 2`, `gap 0 = {1, 2}` of length 2 pinned at `s = 1` = `x₃`, `gap 1 = 0`)
      have hcard : V03.1.card = 2 := by simp only [V03]; decide
      rw [pi_integral_card_one hl (show V03.1.card - 1 = 1 by rw [hcard]), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [qLaw_ae_mem_Icc hl] with x₃ hx₃
      have hgl0 : gapLen V03.1 (finCycPrev ⟨1, by simp only [V03]; decide⟩) = 2 := by
        rw [gapLen_eq_compGapLen]; simp only [V03]; decide
      have hgl1 : gapLen V03.1 (finCycPrev ⟨0, by simp only [V03]; decide⟩) = 0 := by
        rw [gapLen_eq_compGapLen]; simp only [V03]; decide
      have hc_eq : c (fun s : Fin V03.1.card => if hs : s.val = 0 then x₀ else x₃) = c ![x₀, x₃] := by
        have hgen : ∀ {n : ℕ} (hn : n = 2) (xs : Fin n → ℝ),
            (∀ s, xs s = ![x₀, x₃] (s.cast hn)) → c xs = c ![x₀, x₃] := by
          intro n hn; subst hn; intro xs hxs; congr 1; funext s; exact hxs s
        exact hgen hcard _ (fun s => by fin_cases s <;> rfl)
      have hg_s0 : sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev ⟨0, by simp only [V03]; decide⟩)) x₀ = 1 := by
        have hgen : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ), sumCactusCondFn hl c gs x₀ = 1 := by
          intro r hr; subst hr; exact fun gs => sumCactusCondFn_zero hl c gs x₀
        exact hgen hgl1 _
      have hg_s1 : sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev ⟨1, by simp only [V03]; decide⟩)) x₃ =
          fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂μ := by
        have hgen : ∀ {r : ℕ} (hr : r = 2) (gs : Fin r → ℝ → ℝ),
            (∀ i : Fin r, gs i = ![fs 1, fs 2] (i.cast hr)) →
            sumCactusCondFn hl c gs x₃ = fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂μ := by
          intro r hr; subst hr; intro gs hgs
          have hfun : gs = ![fs 1, fs 2] := funext hgs
          rw [hfun, sumCactusCondFn_two hl hc_cont hc_odd ![fs 1, fs 2]
            (fun i => by fin_cases i <;> exact hfs _) hx₃]
          rfl
        exact hgen hgl0 _ (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 1, fs 2] (i.cast hgl0)) = fs 1 by
              change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V03.1 fs _ i 1 ?_
            rw [h0]; simp only [V03]; decide
          · rw [show (![fs 1, fs 2] (i.cast hgl0)) = fs 2 by
              change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V03.1 fs _ i 2 ?_
            rw [h1]; simp only [V03]; decide)
      dsimp only
      rw [hc_eq]
      have hp2 : (∏ s : Fin V03.1.card,
          fs (outerIdx V03.1 s) (if hs : s.val = 0 then x₀ else x₃) *
            sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev s)) (if hs : s.val = 0 then x₀ else x₃)) =
          (fs 0 x₀ * 1) * (fs 3 x₃ * (fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂μ)) := by
        rw [Fintype.prod_equiv (finCongr hcard) _ (fun i : Fin 2 =>
            fs (outerIdx V03.1 (i.cast hcard.symm)) (if hs : (i.cast hcard.symm).val = 0 then x₀ else x₃) *
              sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev (i.cast hcard.symm)))
                (if hs : (i.cast hcard.symm).val = 0 then x₀ else x₃)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_two]
        change (fs (outerIdx V03.1 ⟨0, _⟩) x₀ * sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev ⟨0, _⟩)) x₀) *
            (fs (outerIdx V03.1 ⟨1, _⟩) x₃ * sumCactusCondFn hl c (gapSubfun V03.1 fs (finCycPrev ⟨1, _⟩)) x₃) = _
        rw [show outerIdx V03.1 ⟨0, by simp only [V03]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V03]; decide,
          show outerIdx V03.1 ⟨1, by simp only [V03]; decide⟩ = 3 by rw [outerIdx_eq_sortedElems]; simp only [V03]; decide,
          hg_s0, hg_s1]
      rw [hp2]; ring
  · -- Every `V ∉ {V0123, V01, V03}` has either `Odd V.card` or a gap of length `1` or `3`!
    intro V _ hnotS
    have hvan : Odd V.1.card ∨ ∃ s : Fin V.1.card,
        gapLen V.1 (finCycPrev s) = 1 ∨ gapLen V.1 (finCycPrev s) = 3 := by
      simp only [gapLen_eq_compGapLen]; revert V hnotS; simp only [S, V0123, V01, V03]; decide
    rcases hvan with hodd | ⟨s₀, hs₀⟩
    · simp_rw [hc_odd V.1.card hodd, zero_mul, integral_zero]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl (V.1.card - 1)] with ys hys
      let xs : Fin V.1.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
      have hxs_I : xs s₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
        dsimp only [xs]; split_ifs
        · exact hx₀
        · exact hys _
      have hz : sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s₀)) (xs s₀) = 0 := by
        rcases hs₀ with h1 | h3
        · have hgen : ∀ {r : ℕ} (hr : r = 1) (gs : Fin r → ℝ → ℝ)
              (hgs : ∀ i, ContinuousOn (gs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))),
              sumCactusCondFn hl c gs (xs s₀) = 0 := by
            intro r hr; subst hr; exact fun gs hgs => sumCactusCondFn_one hl hc_cont hc_odd gs hgs hxs_I
          exact hgen h1 _ (fun _ => hfs _)
        · have hgen : ∀ {r : ℕ} (hr : r = 3) (gs : Fin r → ℝ → ℝ)
              (hgs : ∀ i, ContinuousOn (gs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))),
              sumCactusCondFn hl c gs (xs s₀) = 0 := by
            intro r hr; subst hr; exact fun gs hgs => sumCactusCondFn_three hl hc_cont hc_odd gs hgs hxs_I
          exact hgen h3 _ (fun _ => hfs _)
      have hprod0 : (∏ s : Fin V.1.card, fs (outerIdx V.1 s) (xs s) *
          sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s)) (xs s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hz, mul_zero])
      change c xs * _ = 0
      rw [hprod0, mul_zero]

/-- Exact 3-term formula for `∑ T : RootedCactus 4, nativeCactusVal hl c T fs`. -/
theorem sum_nativeCactusVal_four {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 4 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ T : RootedCactus 4, nativeCactusVal hl c T fs) =
      ∫ x₀,
        ((fs 0 x₀ * ∫ x₁, ∫ x₂, ∫ x₃, c ![x₀, x₁, x₂, x₃] * fs 1 x₁ * fs 2 x₂ * fs 3 x₃
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
         (fs 0 x₀ * fs 2 x₀ * (∫ x₁, c ![x₀, x₁] * fs 1 x₁ ∂(qLaw hl : Measure ℝ)) *
            (∫ x₃, c ![x₀, x₃] * fs 3 x₃ ∂(qLaw hl : Measure ℝ))) +
         (fs 0 x₀ * ∫ x₃, c ![x₀, x₃] * fs 3 x₃ * fs 1 x₃ *
            (∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂(qLaw hl : Measure ℝ)) ∂(qLaw hl : Measure ℝ)))
        ∂(qLaw hl : Measure ℝ) := by
  have h1 : (∑ T : RootedCactus 4, nativeCactusVal hl c T fs) =
      ∫ x₀, sumCactusCondFn hl c fs x₀ ∂(qLaw hl : Measure ℝ) := by
    unfold nativeCactusVal sumCactusCondFn
    rw [integral_finset_sum Finset.univ (fun T _ =>
      qLaw_integrable_of_continuousOn hl (nativeCactusCondFn_continuousOn hl hc_cont T fs hfs))]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  exact sumCactusCondFn_four hl hc_cont hc_odd fs hfs hx₀

/-- Exact 8-outer-block (= 12-cactus) expansion of `∑ T : RootedCactus 6, nativeCactusVal hl c T fs`
for any odd-vanishing continuous cumulant density family `c`. -/
theorem sum_nativeCactusVal_six {lam : ℝ} (hl : 0 < lam)
    {c : {r : ℕ} → (Fin r → ℝ) → ℝ}
    (hc_cont : ∀ r, ContinuousOn (c (r := r))
      (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hc_odd : ∀ r, Odd r → ∀ xs : Fin r → ℝ, c xs = 0)
    (fs : Fin 6 → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ T : RootedCactus 6, nativeCactusVal hl c T fs) =
      -- (1) V = {0,1,2,3,4,5}
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅,
          c ![x₀, x₁, x₂, x₃, x₄, x₅] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 3 x₃ * fs 4 x₄ * fs 5 x₅
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (2) V = {0,1,2,3} (gap {4,5} at x₀)
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
          c ![x₀, x₁, x₂, x₃] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 3 x₃ *
            (fs 4 x₀ * ∫ x₅, c ![x₀, x₅] * fs 5 x₅ ∂(qLaw hl : Measure ℝ))
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (3) V = {0,1,2,5} (gap {3,4} at x₅)
      (∫ x₀, ∫ x₁, ∫ x₂, ∫ x₅,
          c ![x₀, x₁, x₂, x₅] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 5 x₅ *
            (fs 3 x₅ * ∫ x₄, c ![x₅, x₄] * fs 4 x₄ ∂(qLaw hl : Measure ℝ))
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (4) V = {0,1,4,5} (gap {2,3} at x₄)
      (∫ x₀, ∫ x₁, ∫ x₄, ∫ x₅,
          c ![x₀, x₁, x₄, x₅] * fs 0 x₀ * fs 1 x₁ * fs 4 x₄ * fs 5 x₅ *
            (fs 2 x₄ * ∫ x₃, c ![x₄, x₃] * fs 3 x₃ ∂(qLaw hl : Measure ℝ))
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (5) V = {0,3,4,5} (gap {1,2} at x₃)
      (∫ x₀, ∫ x₃, ∫ x₄, ∫ x₅,
          c ![x₀, x₃, x₄, x₅] * fs 0 x₀ * fs 3 x₃ * fs 4 x₄ * fs 5 x₅ *
            (fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂(qLaw hl : Measure ℝ))
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (6) V = {0,1} (gap {2,3,4,5} of size 4 at x₀)
      (∫ x₀, ∫ x₁, c ![x₀, x₁] * fs 0 x₀ * fs 1 x₁ * sumCactusCondFn hl c ![fs 2, fs 3, fs 4, fs 5] x₀
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (7) V = {0,3} (gap {1,2} at x₃, gap {4,5} at x₀)
      (∫ x₀, ∫ x₃, c ![x₀, x₃] * fs 0 x₀ * fs 3 x₃ *
          (fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂(qLaw hl : Measure ℝ)) *
          (fs 4 x₀ * ∫ x₅, c ![x₀, x₅] * fs 5 x₅ ∂(qLaw hl : Measure ℝ))
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
      -- (8) V = {0,5} (gap {1,2,3,4} of size 4 at x₅)
      (∫ x₀, ∫ x₅, c ![x₀, x₅] * fs 0 x₀ * fs 5 x₅ * sumCactusCondFn hl c ![fs 1, fs 2, fs 3, fs 4] x₅
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  rw [sum_nativeCactusVal_succ_eq hl hc_cont fs hfs]
  let V1 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 1, 2, 3, 4, 5}, by decide⟩
  let V2 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 1, 2, 3}, by decide⟩
  let V3 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 1, 2, 5}, by decide⟩
  let V4 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 1, 4, 5}, by decide⟩
  let V5 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 3, 4, 5}, by decide⟩
  let V6 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 1}, by decide⟩
  let V7 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 3}, by decide⟩
  let V8 : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := ⟨{0, 5}, by decide⟩
  let S : Finset {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} := {V1, V2, V3, V4, V5, V6, V7, V8}
  have hsub : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · -- Expand the 8-element sum
    have hS_sum : ∀ F : {V : Finset (Fin 6) // (⟨0, Nat.succ_pos 5⟩ : Fin 6) ∈ V} → ℝ,
        (∑ V ∈ S, F V) = F V1 + F V2 + F V3 + F V4 + F V5 + F V6 + F V7 + F V8 := fun F => by
      have h1 : V1 ∉ ({V2, V3, V4, V5, V6, V7, V8} : Finset _) := by simp only [V1, V2, V3, V4, V5, V6, V7, V8]; decide
      have h2 : V2 ∉ ({V3, V4, V5, V6, V7, V8} : Finset _) := by simp only [V2, V3, V4, V5, V6, V7, V8]; decide
      have h3 : V3 ∉ ({V4, V5, V6, V7, V8} : Finset _) := by simp only [V3, V4, V5, V6, V7, V8]; decide
      have h4 : V4 ∉ ({V5, V6, V7, V8} : Finset _) := by simp only [V4, V5, V6, V7, V8]; decide
      have h5 : V5 ∉ ({V6, V7, V8} : Finset _) := by simp only [V5, V6, V7, V8]; decide
      have h6 : V6 ∉ ({V7, V8} : Finset _) := by simp only [V6, V7, V8]; decide
      have h7 : V7 ≠ V8 := by simp only [V7, V8]; decide
      simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_pair h7]
      ring
    rw [hS_sum]
    -- Helper to simplify `sumCactusCondFn` on a length-0, length-2, or length-4 gap
    have hgap0 : ∀ {r : ℕ} (hr : r = 0) (gs : Fin r → ℝ → ℝ) (z : ℝ), sumCactusCondFn hl c gs z = 1 := by
      intro r hr; subst hr; exact fun gs z => sumCactusCondFn_zero hl c gs z
    have hgap2 : ∀ {r : ℕ} (hr : r = 2) (gs : Fin r → ℝ → ℝ) (g0 g1 : ℝ → ℝ),
        (∀ i : Fin r, gs i = ![g0, g1] (i.cast hr)) →
        ContinuousOn g0 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn g1 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ∀ {z : ℝ}, z ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        sumCactusCondFn hl c gs z = g0 z * ∫ y, c ![z, y] * g1 y ∂μ := by
      intro r hr; subst hr; intro gs g0 g1 hgs hg0 hg1 z hz
      have hfun : gs = ![g0, g1] := funext hgs
      rw [hfun, sumCactusCondFn_two hl hc_cont hc_odd ![g0, g1]
        (fun i => by fin_cases i; exact hg0; exact hg1) hz]; rfl
    have hgap4 : ∀ {r : ℕ} (hr : r = 4) (gs : Fin r → ℝ → ℝ) (g0 g1 g2 g3 : ℝ → ℝ),
        (∀ i : Fin r, gs i = ![g0, g1, g2, g3] (i.cast hr)) →
        ∀ z : ℝ, sumCactusCondFn hl c gs z = sumCactusCondFn hl c ![g0, g1, g2, g3] z := by
      intro r hr; subst hr; intro gs g0 g1 g2 g3 hgs z
      have hfun : gs = ![g0, g1, g2, g3] := funext hgs
      rw [hfun]
    -- Helper to convert `Measure.pi` on `Fin V.card` to `Fin n`
    have hpi_cast : ∀ {m n : ℕ} (hmn : m = n) (F : (Fin m → ℝ) → ℝ) (G : (Fin n → ℝ) → ℝ),
        (∀ xs : Fin n → ℝ, (∀ i, xs i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
          F (fun i => xs (i.cast hmn)) = G xs) →
        (∫ xs : Fin m → ℝ, F xs ∂(Measure.pi fun _ : Fin m => μ)) =
          ∫ xs : Fin n → ℝ, G xs ∂(Measure.pi fun _ : Fin n => μ) := by
      intro m n hmn; subst hmn; intro F G hFG
      refine integral_congr_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl m] with xs hxs
      exact hFG xs hxs
    -- Match each of the 8 summands!
    have hcont_c2 : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn (fun z : ℝ => ∫ y, c ![z, y] * g y ∂μ)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      intro g hg
      have h1 : ContinuousOn (fun z : ℝ => sumCactusCondFn hl c ![fun _ => (1 : ℝ), g] z)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
        unfold sumCactusCondFn
        exact continuousOn_finset_sum Finset.univ fun T _ =>
          nativeCactusCondFn_continuousOn hl hc_cont T ![fun _ => (1 : ℝ), g]
            (fun i => by fin_cases i; exact continuousOn_const; exact hg)
      refine h1.congr fun z hz => ?_
      symm
      rw [sumCactusCondFn_two hl hc_cont hc_odd ![fun _ => (1 : ℝ), g]
        (fun i => by fin_cases i; exact continuousOn_const; exact hg) hz]
      simp [μ]
    have hcont_c4 : ∀ (g0 g1 g2 g3 : ℝ → ℝ),
        ContinuousOn g0 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn g1 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn g2 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn g3 (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn (fun z : ℝ => sumCactusCondFn hl c ![g0, g1, g2, g3] z)
          (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
      intro g0 g1 g2 g3 h0 h1 h2 h3
      unfold sumCactusCondFn
      exact continuousOn_finset_sum Finset.univ fun T _ =>
        nativeCactusCondFn_continuousOn hl hc_cont T ![g0, g1, g2, g3]
          (fun i => by fin_cases i; exact h0; exact h1; exact h2; exact h3)
    have hcoord : ∀ {n : ℕ} (i : Fin n) {g : ℝ → ℝ},
        ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        ContinuousOn (fun xs : Fin n → ℝ => g (xs i))
          (Set.pi Set.univ fun _ : Fin n => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      fun i _ hg => hg.comp (continuous_apply i).continuousOn fun xs h => h i (Set.mem_univ _)
    -- Prove each of the 8 equalities
    have hT1 : (∫ xs : Fin V1.1.card → ℝ, c xs * ∏ s : Fin V1.1.card,
          fs (outerIdx V1.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V1.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V1.1.card => μ)) =
        ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, ∫ x₅,
          c ![x₀, x₁, x₂, x₃, x₄, x₅] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 3 x₃ * fs 4 x₄ * fs 5 x₅
          ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
      have hc1 : V1.1.card = 6 := by simp only [V1]; decide
      rw [hpi_cast hc1 _ (fun xs : Fin 6 → ℝ =>
          c xs * fs 0 (xs 0) * fs 1 (xs 1) * fs 2 (xs 2) * fs 3 (xs 3) * fs 4 (xs 4) * fs 5 (xs 5)) (fun xs _ => by
        have hgl : ∀ s : Fin V1.1.card, gapLen V1.1 (finCycPrev s) = 0 := by
          simp only [gapLen_eq_compGapLen, V1]; decide
        have hs0 : ∀ s : Fin V1.1.card, sumCactusCondFn hl c (gapSubfun V1.1 fs (finCycPrev s)) (xs (s.cast hc1)) = 1 :=
          fun s => hgap0 (hgl s) _ _
        have hce : c (fun i : Fin V1.1.card => xs (i.cast hc1)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 6) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc1 _ (fun _ => rfl)
        rw [hce]; simp_rw [hs0, mul_one]
        have ho1 : ∀ s : Fin V1.1.card, (outerIdx V1.1 s).val = s.val := by
          simp only [outerIdx_eq_sortedElems, V1]; decide
        rw [Fintype.prod_equiv (finCongr hc1) _ (fun i : Fin 6 => fs i (xs i)) (fun s => by
          congr 1; exact Fin.ext (ho1 s))]
        rw [Fin.prod_univ_six]; ring)]
      refine pi_integral_fin6 hl ?_
      exact ((((((hc_cont 6).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 1))).mul (hcoord 2 (hfs 2))).mul
        (hcoord 3 (hfs 3))).mul (hcoord 4 (hfs 4))).mul (hcoord 5 (hfs 5))
    have hT2 : (∫ xs : Fin V2.1.card → ℝ, c xs * ∏ s : Fin V2.1.card,
          fs (outerIdx V2.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V2.1.card => μ)) =
        ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
          c ![x₀, x₁, x₂, x₃] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 3 x₃ *
            (fs 4 x₀ * ∫ x₅, c ![x₀, x₅] * fs 5 x₅ ∂μ)
          ∂μ ∂μ ∂μ ∂μ := by
      have hc2 : V2.1.card = 4 := by simp only [V2]; decide
      rw [hpi_cast hc2 _ (fun xs : Fin 4 → ℝ =>
          c xs * fs 0 (xs 0) * fs 1 (xs 1) * fs 2 (xs 2) * fs 3 (xs 3) *
            (fs 4 (xs 0) * ∫ x₅, c ![xs 0, x₅] * fs 5 x₅ ∂μ)) (fun xs hxs => by
        have hce : c (fun i : Fin V2.1.card => xs (i.cast hc2)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 4) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc2 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc2) _ (fun i : Fin 4 =>
            fs (outerIdx V2.1 (i.cast hc2.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev (i.cast hc2.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_four]
        change c xs * (fs (outerIdx V2.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V2.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev ⟨1, _⟩)) (xs 1)) *
          (fs (outerIdx V2.1 ⟨2, _⟩) (xs 2) * sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev ⟨2, _⟩)) (xs 2)) *
          (fs (outerIdx V2.1 ⟨3, _⟩) (xs 3) * sumCactusCondFn hl c (gapSubfun V2.1 fs (finCycPrev ⟨3, _⟩)) (xs 3))) = _
        have hgl0 : gapLen V2.1 (finCycPrev ⟨0, by simp only [V2]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V2]; decide
        have hg0 := hgap2 hgl0 (gapSubfun V2.1 fs (finCycPrev ⟨0, by simp only [V2]; decide⟩)) (fs 4) (fs 5) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 4, fs 5] (i.cast hgl0)) = fs 4 by change ![fs 4, fs 5] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V2.1 fs _ i 4 ?_; rw [h0]; simp only [V2]; decide
          · rw [show (![fs 4, fs 5] (i.cast hgl0)) = fs 5 by change ![fs 4, fs 5] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V2.1 fs _ i 5 ?_; rw [h1]; simp only [V2]; decide)
          (hfs 4) (hfs 5) (hxs 0)
        have hg1 := hgap0 (show gapLen V2.1 (finCycPrev ⟨1, by simp only [V2]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V2]; decide) (gapSubfun V2.1 fs (finCycPrev ⟨1, by simp only [V2]; decide⟩)) (xs 1)
        have hg2 := hgap0 (show gapLen V2.1 (finCycPrev ⟨2, by simp only [V2]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V2]; decide) (gapSubfun V2.1 fs (finCycPrev ⟨2, by simp only [V2]; decide⟩)) (xs 2)
        have hg3 := hgap0 (show gapLen V2.1 (finCycPrev ⟨3, by simp only [V2]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V2]; decide) (gapSubfun V2.1 fs (finCycPrev ⟨3, by simp only [V2]; decide⟩)) (xs 3)
        rw [hg0, hg1, hg2, hg3,
          show outerIdx V2.1 ⟨0, by simp only [V2]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V2]; decide,
          show outerIdx V2.1 ⟨1, by simp only [V2]; decide⟩ = 1 by rw [outerIdx_eq_sortedElems]; simp only [V2]; decide,
          show outerIdx V2.1 ⟨2, by simp only [V2]; decide⟩ = 2 by rw [outerIdx_eq_sortedElems]; simp only [V2]; decide,
          show outerIdx V2.1 ⟨3, by simp only [V2]; decide⟩ = 3 by rw [outerIdx_eq_sortedElems]; simp only [V2]; decide]; ring)]
      refine pi_integral_fin4 hl ?_
      exact (((((hc_cont 4).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 1))).mul (hcoord 2 (hfs 2))).mul
        (hcoord 3 (hfs 3))).mul ((hcoord 0 (hfs 4)).mul (hcoord 0 (hcont_c2 (fs 5) (hfs 5))))
    have hT3 : (∫ xs : Fin V3.1.card → ℝ, c xs * ∏ s : Fin V3.1.card,
          fs (outerIdx V3.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V3.1.card => μ)) =
        ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₅,
          c ![x₀, x₁, x₂, x₅] * fs 0 x₀ * fs 1 x₁ * fs 2 x₂ * fs 5 x₅ *
            (fs 3 x₅ * ∫ x₄, c ![x₅, x₄] * fs 4 x₄ ∂μ)
          ∂μ ∂μ ∂μ ∂μ := by
      have hc3 : V3.1.card = 4 := by simp only [V3]; decide
      rw [hpi_cast hc3 _ (fun xs : Fin 4 → ℝ =>
          c xs * fs 0 (xs 0) * fs 1 (xs 1) * fs 2 (xs 2) * fs 5 (xs 3) *
            (fs 3 (xs 3) * ∫ x₄, c ![xs 3, x₄] * fs 4 x₄ ∂μ)) (fun xs hxs => by
        have hce : c (fun i : Fin V3.1.card => xs (i.cast hc3)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 4) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc3 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc3) _ (fun i : Fin 4 =>
            fs (outerIdx V3.1 (i.cast hc3.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev (i.cast hc3.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_four]
        change c xs * (fs (outerIdx V3.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V3.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev ⟨1, _⟩)) (xs 1)) *
          (fs (outerIdx V3.1 ⟨2, _⟩) (xs 2) * sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev ⟨2, _⟩)) (xs 2)) *
          (fs (outerIdx V3.1 ⟨3, _⟩) (xs 3) * sumCactusCondFn hl c (gapSubfun V3.1 fs (finCycPrev ⟨3, _⟩)) (xs 3))) = _
        have hg0 := hgap0 (show gapLen V3.1 (finCycPrev ⟨0, by simp only [V3]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V3]; decide) (gapSubfun V3.1 fs (finCycPrev ⟨0, by simp only [V3]; decide⟩)) (xs 0)
        have hg1 := hgap0 (show gapLen V3.1 (finCycPrev ⟨1, by simp only [V3]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V3]; decide) (gapSubfun V3.1 fs (finCycPrev ⟨1, by simp only [V3]; decide⟩)) (xs 1)
        have hg2 := hgap0 (show gapLen V3.1 (finCycPrev ⟨2, by simp only [V3]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V3]; decide) (gapSubfun V3.1 fs (finCycPrev ⟨2, by simp only [V3]; decide⟩)) (xs 2)
        have hgl3 : gapLen V3.1 (finCycPrev ⟨3, by simp only [V3]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V3]; decide
        have hg3 := hgap2 hgl3 (gapSubfun V3.1 fs (finCycPrev ⟨3, by simp only [V3]; decide⟩)) (fs 3) (fs 4) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 3, fs 4] (i.cast hgl3)) = fs 3 by change ![fs 3, fs 4] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V3.1 fs _ i 3 ?_; rw [h0]; simp only [V3]; decide
          · rw [show (![fs 3, fs 4] (i.cast hgl3)) = fs 4 by change ![fs 3, fs 4] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V3.1 fs _ i 4 ?_; rw [h1]; simp only [V3]; decide)
          (hfs 3) (hfs 4) (hxs 3)
        rw [hg0, hg1, hg2, hg3,
          show outerIdx V3.1 ⟨0, by simp only [V3]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V3]; decide,
          show outerIdx V3.1 ⟨1, by simp only [V3]; decide⟩ = 1 by rw [outerIdx_eq_sortedElems]; simp only [V3]; decide,
          show outerIdx V3.1 ⟨2, by simp only [V3]; decide⟩ = 2 by rw [outerIdx_eq_sortedElems]; simp only [V3]; decide,
          show outerIdx V3.1 ⟨3, by simp only [V3]; decide⟩ = 5 by rw [outerIdx_eq_sortedElems]; simp only [V3]; decide]; ring)]
      refine pi_integral_fin4 hl ?_
      exact (((((hc_cont 4).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 1))).mul (hcoord 2 (hfs 2))).mul
        (hcoord 3 (hfs 5))).mul ((hcoord 3 (hfs 3)).mul (hcoord 3 (hcont_c2 (fs 4) (hfs 4))))
    have hT4 : (∫ xs : Fin V4.1.card → ℝ, c xs * ∏ s : Fin V4.1.card,
          fs (outerIdx V4.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V4.1.card => μ)) =
        ∫ x₀, ∫ x₁, ∫ x₄, ∫ x₅,
          c ![x₀, x₁, x₄, x₅] * fs 0 x₀ * fs 1 x₁ * fs 4 x₄ * fs 5 x₅ *
            (fs 2 x₄ * ∫ x₃, c ![x₄, x₃] * fs 3 x₃ ∂μ)
          ∂μ ∂μ ∂μ ∂μ := by
      have hc4 : V4.1.card = 4 := by simp only [V4]; decide
      rw [hpi_cast hc4 _ (fun xs : Fin 4 → ℝ =>
          c xs * fs 0 (xs 0) * fs 1 (xs 1) * fs 4 (xs 2) * fs 5 (xs 3) *
            (fs 2 (xs 2) * ∫ x₃, c ![xs 2, x₃] * fs 3 x₃ ∂μ)) (fun xs hxs => by
        have hce : c (fun i : Fin V4.1.card => xs (i.cast hc4)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 4) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc4 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc4) _ (fun i : Fin 4 =>
            fs (outerIdx V4.1 (i.cast hc4.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev (i.cast hc4.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_four]
        change c xs * (fs (outerIdx V4.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V4.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev ⟨1, _⟩)) (xs 1)) *
          (fs (outerIdx V4.1 ⟨2, _⟩) (xs 2) * sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev ⟨2, _⟩)) (xs 2)) *
          (fs (outerIdx V4.1 ⟨3, _⟩) (xs 3) * sumCactusCondFn hl c (gapSubfun V4.1 fs (finCycPrev ⟨3, _⟩)) (xs 3))) = _
        have hg0 := hgap0 (show gapLen V4.1 (finCycPrev ⟨0, by simp only [V4]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V4]; decide) (gapSubfun V4.1 fs (finCycPrev ⟨0, by simp only [V4]; decide⟩)) (xs 0)
        have hg1 := hgap0 (show gapLen V4.1 (finCycPrev ⟨1, by simp only [V4]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V4]; decide) (gapSubfun V4.1 fs (finCycPrev ⟨1, by simp only [V4]; decide⟩)) (xs 1)
        have hgl2 : gapLen V4.1 (finCycPrev ⟨2, by simp only [V4]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V4]; decide
        have hg2 := hgap2 hgl2 (gapSubfun V4.1 fs (finCycPrev ⟨2, by simp only [V4]; decide⟩)) (fs 2) (fs 3) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 2, fs 3] (i.cast hgl2)) = fs 2 by change ![fs 2, fs 3] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V4.1 fs _ i 2 ?_; rw [h0]; simp only [V4]; decide
          · rw [show (![fs 2, fs 3] (i.cast hgl2)) = fs 3 by change ![fs 2, fs 3] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V4.1 fs _ i 3 ?_; rw [h1]; simp only [V4]; decide)
          (hfs 2) (hfs 3) (hxs 2)
        have hg3 := hgap0 (show gapLen V4.1 (finCycPrev ⟨3, by simp only [V4]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V4]; decide) (gapSubfun V4.1 fs (finCycPrev ⟨3, by simp only [V4]; decide⟩)) (xs 3)
        rw [hg0, hg1, hg2, hg3,
          show outerIdx V4.1 ⟨0, by simp only [V4]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V4]; decide,
          show outerIdx V4.1 ⟨1, by simp only [V4]; decide⟩ = 1 by rw [outerIdx_eq_sortedElems]; simp only [V4]; decide,
          show outerIdx V4.1 ⟨2, by simp only [V4]; decide⟩ = 4 by rw [outerIdx_eq_sortedElems]; simp only [V4]; decide,
          show outerIdx V4.1 ⟨3, by simp only [V4]; decide⟩ = 5 by rw [outerIdx_eq_sortedElems]; simp only [V4]; decide]; ring)]
      refine pi_integral_fin4 hl ?_
      exact (((((hc_cont 4).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 1))).mul (hcoord 2 (hfs 4))).mul
        (hcoord 3 (hfs 5))).mul ((hcoord 2 (hfs 2)).mul (hcoord 2 (hcont_c2 (fs 3) (hfs 3))))
    have hT5 : (∫ xs : Fin V5.1.card → ℝ, c xs * ∏ s : Fin V5.1.card,
          fs (outerIdx V5.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V5.1.card => μ)) =
        ∫ x₀, ∫ x₃, ∫ x₄, ∫ x₅,
          c ![x₀, x₃, x₄, x₅] * fs 0 x₀ * fs 3 x₃ * fs 4 x₄ * fs 5 x₅ *
            (fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂μ)
          ∂μ ∂μ ∂μ ∂μ := by
      have hc5 : V5.1.card = 4 := by simp only [V5]; decide
      rw [hpi_cast hc5 _ (fun xs : Fin 4 → ℝ =>
          c xs * fs 0 (xs 0) * fs 3 (xs 1) * fs 4 (xs 2) * fs 5 (xs 3) *
            (fs 1 (xs 1) * ∫ x₂, c ![xs 1, x₂] * fs 2 x₂ ∂μ)) (fun xs hxs => by
        have hce : c (fun i : Fin V5.1.card => xs (i.cast hc5)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 4) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc5 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc5) _ (fun i : Fin 4 =>
            fs (outerIdx V5.1 (i.cast hc5.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev (i.cast hc5.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_four]
        change c xs * (fs (outerIdx V5.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V5.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev ⟨1, _⟩)) (xs 1)) *
          (fs (outerIdx V5.1 ⟨2, _⟩) (xs 2) * sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev ⟨2, _⟩)) (xs 2)) *
          (fs (outerIdx V5.1 ⟨3, _⟩) (xs 3) * sumCactusCondFn hl c (gapSubfun V5.1 fs (finCycPrev ⟨3, _⟩)) (xs 3))) = _
        have hg0 := hgap0 (show gapLen V5.1 (finCycPrev ⟨0, by simp only [V5]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V5]; decide) (gapSubfun V5.1 fs (finCycPrev ⟨0, by simp only [V5]; decide⟩)) (xs 0)
        have hgl1 : gapLen V5.1 (finCycPrev ⟨1, by simp only [V5]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V5]; decide
        have hg1 := hgap2 hgl1 (gapSubfun V5.1 fs (finCycPrev ⟨1, by simp only [V5]; decide⟩)) (fs 1) (fs 2) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 1, fs 2] (i.cast hgl1)) = fs 1 by change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V5.1 fs _ i 1 ?_; rw [h0]; simp only [V5]; decide
          · rw [show (![fs 1, fs 2] (i.cast hgl1)) = fs 2 by change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V5.1 fs _ i 2 ?_; rw [h1]; simp only [V5]; decide)
          (hfs 1) (hfs 2) (hxs 1)
        have hg2 := hgap0 (show gapLen V5.1 (finCycPrev ⟨2, by simp only [V5]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V5]; decide) (gapSubfun V5.1 fs (finCycPrev ⟨2, by simp only [V5]; decide⟩)) (xs 2)
        have hg3 := hgap0 (show gapLen V5.1 (finCycPrev ⟨3, by simp only [V5]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V5]; decide) (gapSubfun V5.1 fs (finCycPrev ⟨3, by simp only [V5]; decide⟩)) (xs 3)
        rw [hg0, hg1, hg2, hg3,
          show outerIdx V5.1 ⟨0, by simp only [V5]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V5]; decide,
          show outerIdx V5.1 ⟨1, by simp only [V5]; decide⟩ = 3 by rw [outerIdx_eq_sortedElems]; simp only [V5]; decide,
          show outerIdx V5.1 ⟨2, by simp only [V5]; decide⟩ = 4 by rw [outerIdx_eq_sortedElems]; simp only [V5]; decide,
          show outerIdx V5.1 ⟨3, by simp only [V5]; decide⟩ = 5 by rw [outerIdx_eq_sortedElems]; simp only [V5]; decide]; ring)]
      refine pi_integral_fin4 hl ?_
      exact (((((hc_cont 4).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 3))).mul (hcoord 2 (hfs 4))).mul
        (hcoord 3 (hfs 5))).mul ((hcoord 1 (hfs 1)).mul (hcoord 1 (hcont_c2 (fs 2) (hfs 2))))
    have hT6 : (∫ xs : Fin V6.1.card → ℝ, c xs * ∏ s : Fin V6.1.card,
          fs (outerIdx V6.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V6.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V6.1.card => μ)) =
        ∫ x₀, ∫ x₁, c ![x₀, x₁] * fs 0 x₀ * fs 1 x₁ * sumCactusCondFn hl c ![fs 2, fs 3, fs 4, fs 5] x₀
          ∂μ ∂μ := by
      have hc6 : V6.1.card = 2 := by simp only [V6]; decide
      rw [hpi_cast hc6 _ (fun xs : Fin 2 → ℝ =>
          c xs * fs 0 (xs 0) * fs 1 (xs 1) * sumCactusCondFn hl c ![fs 2, fs 3, fs 4, fs 5] (xs 0)) (fun xs _ => by
        have hce : c (fun i : Fin V6.1.card => xs (i.cast hc6)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 2) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc6 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc6) _ (fun i : Fin 2 =>
            fs (outerIdx V6.1 (i.cast hc6.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V6.1 fs (finCycPrev (i.cast hc6.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_two]
        change c xs * (fs (outerIdx V6.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V6.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V6.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V6.1 fs (finCycPrev ⟨1, _⟩)) (xs 1))) = _
        have hgl0 : gapLen V6.1 (finCycPrev ⟨0, by simp only [V6]; decide⟩) = 4 := by
          rw [gapLen_eq_compGapLen]; simp only [V6]; decide
        have hg0 := hgap4 hgl0 (gapSubfun V6.1 fs (finCycPrev ⟨0, by simp only [V6]; decide⟩)) (fs 2) (fs 3) (fs 4) (fs 5) (fun i => by
          have hi : i.val < 4 := by have := i.isLt; omega
          match hv : i.val with
          | 0 =>
            rw [show (![fs 2, fs 3, fs 4, fs 5] (i.cast hgl0)) = fs 2 by change ![fs 2, fs 3, fs 4, fs 5] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V6.1 fs _ i 2 ?_; rw [hv]; simp only [V6]; decide
          | 1 =>
            rw [show (![fs 2, fs 3, fs 4, fs 5] (i.cast hgl0)) = fs 3 by change ![fs 2, fs 3, fs 4, fs 5] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V6.1 fs _ i 3 ?_; rw [hv]; simp only [V6]; decide
          | 2 =>
            rw [show (![fs 2, fs 3, fs 4, fs 5] (i.cast hgl0)) = fs 4 by change ![fs 2, fs 3, fs 4, fs 5] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V6.1 fs _ i 4 ?_; rw [hv]; simp only [V6]; decide
          | 3 =>
            rw [show (![fs 2, fs 3, fs 4, fs 5] (i.cast hgl0)) = fs 5 by change ![fs 2, fs 3, fs 4, fs 5] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V6.1 fs _ i 5 ?_; rw [hv]; simp only [V6]; decide
          | _ + 4 => omega) (xs 0)
        have hg1 := hgap0 (show gapLen V6.1 (finCycPrev ⟨1, by simp only [V6]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V6]; decide) (gapSubfun V6.1 fs (finCycPrev ⟨1, by simp only [V6]; decide⟩)) (xs 1)
        rw [hg0, hg1,
          show outerIdx V6.1 ⟨0, by simp only [V6]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V6]; decide,
          show outerIdx V6.1 ⟨1, by simp only [V6]; decide⟩ = 1 by rw [outerIdx_eq_sortedElems]; simp only [V6]; decide]; ring)]
      refine pi_integral_fin2 hl ?_
      exact (((hc_cont 2).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 1))).mul
        (hcoord 0 (hcont_c4 (fs 2) (fs 3) (fs 4) (fs 5) (hfs 2) (hfs 3) (hfs 4) (hfs 5)))
    have hT7 : (∫ xs : Fin V7.1.card → ℝ, c xs * ∏ s : Fin V7.1.card,
          fs (outerIdx V7.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V7.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V7.1.card => μ)) =
        ∫ x₀, ∫ x₃, c ![x₀, x₃] * fs 0 x₀ * fs 3 x₃ *
          (fs 1 x₃ * ∫ x₂, c ![x₃, x₂] * fs 2 x₂ ∂μ) *
          (fs 4 x₀ * ∫ x₅, c ![x₀, x₅] * fs 5 x₅ ∂μ)
          ∂μ ∂μ := by
      have hc7 : V7.1.card = 2 := by simp only [V7]; decide
      rw [hpi_cast hc7 _ (fun xs : Fin 2 → ℝ =>
          c xs * fs 0 (xs 0) * fs 3 (xs 1) *
            (fs 1 (xs 1) * ∫ x₂, c ![xs 1, x₂] * fs 2 x₂ ∂μ) *
            (fs 4 (xs 0) * ∫ x₅, c ![xs 0, x₅] * fs 5 x₅ ∂μ)) (fun xs hxs => by
        have hce : c (fun i : Fin V7.1.card => xs (i.cast hc7)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 2) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc7 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc7) _ (fun i : Fin 2 =>
            fs (outerIdx V7.1 (i.cast hc7.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V7.1 fs (finCycPrev (i.cast hc7.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_two]
        change c xs * (fs (outerIdx V7.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V7.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V7.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V7.1 fs (finCycPrev ⟨1, _⟩)) (xs 1))) = _
        have hgl0 : gapLen V7.1 (finCycPrev ⟨0, by simp only [V7]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V7]; decide
        have hg0 := hgap2 hgl0 (gapSubfun V7.1 fs (finCycPrev ⟨0, by simp only [V7]; decide⟩)) (fs 4) (fs 5) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 4, fs 5] (i.cast hgl0)) = fs 4 by change ![fs 4, fs 5] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V7.1 fs _ i 4 ?_; rw [h0]; simp only [V7]; decide
          · rw [show (![fs 4, fs 5] (i.cast hgl0)) = fs 5 by change ![fs 4, fs 5] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V7.1 fs _ i 5 ?_; rw [h1]; simp only [V7]; decide)
          (hfs 4) (hfs 5) (hxs 0)
        have hgl1 : gapLen V7.1 (finCycPrev ⟨1, by simp only [V7]; decide⟩) = 2 := by
          rw [gapLen_eq_compGapLen]; simp only [V7]; decide
        have hg1 := hgap2 hgl1 (gapSubfun V7.1 fs (finCycPrev ⟨1, by simp only [V7]; decide⟩)) (fs 1) (fs 2) (fun i => by
          have h01' : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases h01' with h0 | h1
          · rw [show (![fs 1, fs 2] (i.cast hgl1)) = fs 1 by change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h0]]
            refine gapSubfun_apply_eq V7.1 fs _ i 1 ?_; rw [h0]; simp only [V7]; decide
          · rw [show (![fs 1, fs 2] (i.cast hgl1)) = fs 2 by change ![fs 1, fs 2] ⟨i.val, _⟩ = _; simp [h1]]
            refine gapSubfun_apply_eq V7.1 fs _ i 2 ?_; rw [h1]; simp only [V7]; decide)
          (hfs 1) (hfs 2) (hxs 1)
        rw [hg0, hg1,
          show outerIdx V7.1 ⟨0, by simp only [V7]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V7]; decide,
          show outerIdx V7.1 ⟨1, by simp only [V7]; decide⟩ = 3 by rw [outerIdx_eq_sortedElems]; simp only [V7]; decide]; ring)]
      refine pi_integral_fin2 hl ?_
      exact ((((hc_cont 2).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 3))).mul
        ((hcoord 1 (hfs 1)).mul (hcoord 1 (hcont_c2 (fs 2) (hfs 2))))).mul
        ((hcoord 0 (hfs 4)).mul (hcoord 0 (hcont_c2 (fs 5) (hfs 5))))
    have hT8 : (∫ xs : Fin V8.1.card → ℝ, c xs * ∏ s : Fin V8.1.card,
          fs (outerIdx V8.1 s) (xs s) * sumCactusCondFn hl c (gapSubfun V8.1 fs (finCycPrev s)) (xs s)
          ∂(Measure.pi fun _ : Fin V8.1.card => μ)) =
        ∫ x₀, ∫ x₅, c ![x₀, x₅] * fs 0 x₀ * fs 5 x₅ * sumCactusCondFn hl c ![fs 1, fs 2, fs 3, fs 4] x₅
          ∂μ ∂μ := by
      have hc8 : V8.1.card = 2 := by simp only [V8]; decide
      rw [hpi_cast hc8 _ (fun xs : Fin 2 → ℝ =>
          c xs * fs 0 (xs 0) * fs 5 (xs 1) * sumCactusCondFn hl c ![fs 1, fs 2, fs 3, fs 4] (xs 1)) (fun xs _ => by
        have hce : c (fun i : Fin V8.1.card => xs (i.cast hc8)) = c xs := by
          have hgen : ∀ {n : ℕ} (hn : n = 2) (ys : Fin n → ℝ), (∀ i, ys i = xs (i.cast hn)) → c ys = c xs := by
            intro n hn; subst hn; intro ys hys; congr 1; funext i; exact hys i
          exact hgen hc8 _ (fun _ => rfl)
        rw [hce, Fintype.prod_equiv (finCongr hc8) _ (fun i : Fin 2 =>
            fs (outerIdx V8.1 (i.cast hc8.symm)) (xs i) *
              sumCactusCondFn hl c (gapSubfun V8.1 fs (finCycPrev (i.cast hc8.symm))) (xs i)) (fun s => by simp [finCongr])]
        rw [Fin.prod_univ_two]
        change c xs * (fs (outerIdx V8.1 ⟨0, _⟩) (xs 0) * sumCactusCondFn hl c (gapSubfun V8.1 fs (finCycPrev ⟨0, _⟩)) (xs 0) *
          (fs (outerIdx V8.1 ⟨1, _⟩) (xs 1) * sumCactusCondFn hl c (gapSubfun V8.1 fs (finCycPrev ⟨1, _⟩)) (xs 1))) = _
        have hg0 := hgap0 (show gapLen V8.1 (finCycPrev ⟨0, by simp only [V8]; decide⟩) = 0 by
          rw [gapLen_eq_compGapLen]; simp only [V8]; decide) (gapSubfun V8.1 fs (finCycPrev ⟨0, by simp only [V8]; decide⟩)) (xs 0)
        have hgl1 : gapLen V8.1 (finCycPrev ⟨1, by simp only [V8]; decide⟩) = 4 := by
          rw [gapLen_eq_compGapLen]; simp only [V8]; decide
        have hg1 := hgap4 hgl1 (gapSubfun V8.1 fs (finCycPrev ⟨1, by simp only [V8]; decide⟩)) (fs 1) (fs 2) (fs 3) (fs 4) (fun i => by
          have hi : i.val < 4 := by have := i.isLt; omega
          match hv : i.val with
          | 0 =>
            rw [show (![fs 1, fs 2, fs 3, fs 4] (i.cast hgl1)) = fs 1 by change ![fs 1, fs 2, fs 3, fs 4] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V8.1 fs _ i 1 ?_; rw [hv]; simp only [V8]; decide
          | 1 =>
            rw [show (![fs 1, fs 2, fs 3, fs 4] (i.cast hgl1)) = fs 2 by change ![fs 1, fs 2, fs 3, fs 4] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V8.1 fs _ i 2 ?_; rw [hv]; simp only [V8]; decide
          | 2 =>
            rw [show (![fs 1, fs 2, fs 3, fs 4] (i.cast hgl1)) = fs 3 by change ![fs 1, fs 2, fs 3, fs 4] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V8.1 fs _ i 3 ?_; rw [hv]; simp only [V8]; decide
          | 3 =>
            rw [show (![fs 1, fs 2, fs 3, fs 4] (i.cast hgl1)) = fs 4 by change ![fs 1, fs 2, fs 3, fs 4] ⟨i.val, _⟩ = _; simp [hv]]
            refine gapSubfun_apply_eq V8.1 fs _ i 4 ?_; rw [hv]; simp only [V8]; decide
          | _ + 4 => omega) (xs 1)
        rw [hg0, hg1,
          show outerIdx V8.1 ⟨0, by simp only [V8]; decide⟩ = 0 by rw [outerIdx_eq_sortedElems]; simp only [V8]; decide,
          show outerIdx V8.1 ⟨1, by simp only [V8]; decide⟩ = 5 by rw [outerIdx_eq_sortedElems]; simp only [V8]; decide]; ring)]
      refine pi_integral_fin2 hl ?_
      exact (((hc_cont 2).mul (hcoord 0 (hfs 0))).mul (hcoord 1 (hfs 5))).mul
        (hcoord 1 (hcont_c4 (fs 1) (fs 2) (fs 3) (fs 4) (hfs 1) (hfs 2) (hfs 3) (hfs 4)))
    rw [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]
  · -- Every `V ∉ S` has either `Odd V.card` or a gap of length `1` or `3`!
    intro V _ hnotS
    have hvan : Odd V.1.card ∨ ∃ s : Fin V.1.card,
        gapLen V.1 (finCycPrev s) = 1 ∨ gapLen V.1 (finCycPrev s) = 3 := by
      simp only [gapLen_eq_compGapLen]; revert V hnotS; simp only [S, V1, V2, V3, V4, V5, V6, V7, V8]; decide
    rcases hvan with hodd | ⟨s₀, hs₀⟩
    · simp_rw [hc_odd V.1.card hodd, zero_mul, integral_zero]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [qLaw_pi_ae_mem_Icc hl V.1.card] with xs hxs
      have hxs_I : xs s₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := hxs s₀
      have hz : sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s₀)) (xs s₀) = 0 := by
        rcases hs₀ with h1 | h3
        · have hgen : ∀ {r : ℕ} (hr : r = 1) (gs : Fin r → ℝ → ℝ)
              (hgs : ∀ i, ContinuousOn (gs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))),
              sumCactusCondFn hl c gs (xs s₀) = 0 := by
            intro r hr; subst hr; exact fun gs hgs => sumCactusCondFn_one hl hc_cont hc_odd gs hgs hxs_I
          exact hgen h1 _ (fun _ => hfs _)
        · have hgen : ∀ {r : ℕ} (hr : r = 3) (gs : Fin r → ℝ → ℝ)
              (hgs : ∀ i, ContinuousOn (gs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))),
              sumCactusCondFn hl c gs (xs s₀) = 0 := by
            intro r hr; subst hr; exact fun gs hgs => sumCactusCondFn_three hl hc_cont hc_odd gs hgs hxs_I
          exact hgen h3 _ (fun _ => hfs _)
      have hprod0 : (∏ s : Fin V.1.card, fs (outerIdx V.1 s) (xs s) *
          sumCactusCondFn hl c (gapSubfun V.1 fs (finCycPrev s)) (xs s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hz, mul_zero])
      change c xs * _ = 0
      rw [hprod0, mul_zero]

end NativeResponseExact

end SixBirdsBH.Replica.Gravitational.WallChart
