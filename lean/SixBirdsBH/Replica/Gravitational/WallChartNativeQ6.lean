import SixBirdsBH.Replica.Gravitational.WallChartNativeCactusSum
import SixBirdsBH.Replica.Gravitational.BohrBeyPotential

/-!
# Native Connected Cumulant Cactus Expansion and Individual Cactus Weak `H^{-37}` Bounds (Q6 Transfer #1)

This module establishes the exact bridge between the finite-dimensional calibrated coarse reference
(`WallCoarseReference`, `WallCoarseSelection`) and the analytic native connected-cumulant densities
`nativeQCumulantDensity` (`WallChartNativeAnalytic`, `WallChartNativeCactusSum`), discharging Gate 1
Q6 Transfer #1.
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

/-! ### Section 1: Exact `c^B → c^Q` Edge Distribution and `nativeContinuousWordMean_eq_sum_cactus` -/

section NativeEdgeDistribution

private theorem ae_pi_mem_Icc {lam : ℝ} (hl : 0 < lam) (m : ℕ) :
    ∀ᵐ ys ∂(Measure.pi fun _ : Fin m => (qLaw hl : Measure ℝ)),
      ys ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have h : ∀ᵐ ys ∂(Measure.pi fun _ : Fin m => (qLaw hl : Measure ℝ)),
      ∀ i : Fin m, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m => (qLaw hl : Measure ℝ)) i).quasiMeasurePreserving.ae
        (qLaw_ae_mem_Icc hl)
  exact h.mono fun ys hys i _ => hys i

/-- Extension of a `SingleTest lam` to all of `ℝ` via projection onto `[-a_λ, a_λ]`. -/
def singleTestExt {lam : ℝ} (hl : 0 < lam) (f : SingleTest lam) (x : ℝ) : ℝ :=
  f (SourceLimit.point hl x)

theorem singleTestExt_continuous {lam : ℝ} (hl : 0 < lam) (f : SingleTest lam) :
    Continuous (singleTestExt hl f) :=
  f.continuous.comp continuous_projIcc

theorem singleTestExt_abs_le {lam : ℝ} (hl : 0 < lam) (f : SingleTest lam) (x : ℝ) :
    |singleTestExt hl f x| ≤ ‖f‖ := by
  simpa [singleTestExt, Real.norm_eq_abs] using f.norm_coe_le_norm (SourceLimit.point hl x)

theorem singleTestExt_probe_eq_eval {lam : ℝ} (hl : 0 < lam) (p : Polynomial ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    singleTestExt hl (Pinch.probe lam p) x = p.eval x := by
  simp only [singleTestExt, Pinch.probe, ContinuousMap.coe_mk, SourceLimit.point]
  rw [Set.projIcc_of_mem _ hx]

theorem singleTestExt_qHermiteBasis_eq {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    singleTestExt hl (qHermiteBasis hl n) x = orthoQHermite lam n x := by
  have h1 := orthoQHermite_eq_qHermiteBasis hl n (SourceLimit.point hl x)
  have hp : (SourceLimit.point hl x).val = x := by
    simp only [SourceLimit.point, Set.projIcc_of_mem _ hx]
  rw [hp] at h1
  exact h1.symm

/-- Cyclic edge-kernel multiplication of a family of block densities `c`. -/
def edgeMulDensity (c : {r : ℕ} → (Fin r → ℝ) → ℝ) (K : ℝ → ℝ → ℝ) :
    {r : ℕ} → (Fin r → ℝ) → ℝ
  | 0, xs => c xs
  | _ + 1, xs => c xs * ∏ s : Fin _, K (xs s) (xs (finCycNext s))

private theorem edgeMulDensity_of_pos (c : {r : ℕ} → (Fin r → ℝ) → ℝ) (K : ℝ → ℝ → ℝ)
    {r : ℕ} (hr : 0 < r) (xs : Fin r → ℝ) :
    edgeMulDensity c K xs = c xs * ∏ s : Fin r, K (xs s) (xs (finCycNext s)) := by
  cases r with
  | zero => omega
  | succ _ => rfl

theorem nativeCactusCondFn_congr_density {lam : ℝ} (hl : 0 < lam)
    (c₁ c₂ : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hceq : ∀ {r : ℕ}, 0 < r → ∀ xs : Fin r → ℝ, c₁ xs = c₂ xs) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (x₀ : ℝ),
      nativeCactusCondFn hl c₁ T fs x₀ = nativeCactusCondFn hl c₂ T fs x₀
  | 0, RootedCactus.empty, _, _ => by simp [nativeCactusCondFn]
  | _ + 1, RootedCactus.node V h0 children, fs, x₀ => by
    unfold nativeCactusCondFn
    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
    dsimp only
    rw [hceq (Finset.card_pos.mpr ⟨_, h0⟩)]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    exact nativeCactusCondFn_congr_density hl c₁ c₂ hceq (children (finCycPrev s)) _ _

theorem nativeCactusVal_congr_density {lam : ℝ} (hl : 0 < lam)
    (c₁ c₂ : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hceq : ∀ {r : ℕ}, 0 < r → ∀ xs : Fin r → ℝ, c₁ xs = c₂ xs)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) :
    nativeCactusVal hl c₁ T fs = nativeCactusVal hl c₂ T fs := by
  unfold nativeCactusVal
  exact integral_congr_ae (Eventually.of_forall fun x₀ =>
    nativeCactusCondFn_congr_density hl c₁ c₂ hceq T fs x₀)

theorem nativeCactusCondFn_edgeMul_nativeQ {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (x₀ : ℝ) :
    nativeCactusCondFn hl (edgeMulDensity (nativeBCumulantDensity hl) (nativeHkerKernel lam)) T fs x₀ =
      nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs x₀ :=
  nativeCactusCondFn_congr_density hl _ _ (fun {r} hr xs => by
    cases r with
    | zero => omega
    | succ m => rfl) T fs x₀

theorem nativeCactusVal_edgeMul_nativeQ {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) :
    nativeCactusVal hl (edgeMulDensity (nativeBCumulantDensity hl) (nativeHkerKernel lam)) T fs =
      nativeCactusVal hl (nativeQCumulantDensity hl) T fs :=
  nativeCactusVal_congr_density hl _ _ (fun {r} hr xs => by
    cases r with
    | zero => omega
    | succ m => rfl) T fs

/-- Evaluation of a separated polynomial kernel `P : SepKernel` on `ℝ × ℝ`. -/
def sepPolyEval (P : SepKernel) (x y : ℝ) : ℝ :=
  (P.map fun pq => pq.1.eval x * pq.2.eval y).sum

theorem sepPolyEval_continuous (P : SepKernel) :
    Continuous (fun p : ℝ × ℝ => sepPolyEval P p.1 p.2) := by
  unfold sepPolyEval
  induction P with
  | nil => simpa using continuous_const
  | cons pq rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((pq.1.continuous.comp continuous_fst).mul (pq.2.continuous.comp continuous_snd)).add ih

theorem sepPolyEval_eq_sepKernelTest {lam : ℝ} (hl : 0 < lam) (P : SepKernel)
    {x y : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    sepPolyEval P x y =
      sepKernelTest lam P (SourceLimit.point hl x, SourceLimit.point hl y) := by
  simp only [sepPolyEval, sepKernelTest, evalSepKernel, ContinuousMap.coe_mk, SourceLimit.point,
    Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]

/-- Edge-indexed `RootedCactus` conditional function, placing kernel `Ks i` on the cyclic edge
leaving slot `i` inside its block. -/
def nativeCactusCondFnEdge {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) :
    {k : ℕ} → (Fin k → ℝ → ℝ → ℝ) → RootedCactus k → (Fin k → ℝ → ℝ) → ℝ → ℝ
  | 0, _, RootedCactus.empty, _, _ => 1
  | _ + 1, Ks, RootedCactus.node V _ children, fs, x₀ =>
      let μ : Measure ℝ := (qLaw hl : Measure ℝ)
      ∫ ys : Fin (V.card - 1) → ℝ,
        let xs : Fin V.card → ℝ :=
          fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
        c xs *
          (∏ s : Fin V.card, Ks (outerIdx V s) (xs s) (xs (finCycNext s))) *
          ∏ s : Fin V.card,
            fs (outerIdx V s) (xs s) *
              nativeCactusCondFnEdge hl c (gapSubfun V Ks (finCycPrev s))
                (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)
      ∂(Measure.pi fun _ : Fin (V.card - 1) => μ)

/-- Edge-indexed `RootedCactus` scalar functional obtained by integrating `nativeCactusCondFnEdge`
over `x₀ ∼ qLaw hl`. -/
def nativeCactusValEdge {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) {k : ℕ} (Ks : Fin k → ℝ → ℝ → ℝ)
    (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) : ℝ :=
  ∫ x₀, nativeCactusCondFnEdge hl c Ks T fs x₀ ∂(qLaw hl : Measure ℝ)

theorem nativeCactusCondFnEdge_const {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) (K : ℝ → ℝ → ℝ) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (x₀ : ℝ),
      nativeCactusCondFnEdge hl c (fun _ => K) T fs x₀ =
        nativeCactusCondFn hl (edgeMulDensity c K) T fs x₀
  | 0, RootedCactus.empty, _, _ => by simp [nativeCactusCondFnEdge, nativeCactusCondFn]
  | k + 1, RootedCactus.node V h0 children, fs, x₀ => by
    unfold nativeCactusCondFnEdge nativeCactusCondFn
    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
    have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    dsimp only
    rw [edgeMulDensity_of_pos c K hr]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    exact nativeCactusCondFnEdge_const hl c K (children (finCycPrev s)) _ _

theorem nativeCactusValEdge_const {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) (K : ℝ → ℝ → ℝ)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) :
    nativeCactusValEdge hl c (fun _ => K) T fs =
      nativeCactusVal hl (edgeMulDensity c K) T fs := by
  unfold nativeCactusValEdge nativeCactusVal
  exact integral_congr_ae (Eventually.of_forall fun x₀ => nativeCactusCondFnEdge_const hl c K T fs x₀)

private theorem finCycPrev_outerIdx_of_gap_zero {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (s : Fin V.card)
    (hgap : gapLen V (finCycPrev s) = 0) :
    finCycPrev (outerIdx V s) = outerIdx V (finCycPrev s) := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let t := finCycPrev s
  have hgap' : gapLen V t = 0 := hgap
  have hs_eq : finCycNext t = s := finCycNext_finCycPrev s
  apply Fin.ext
  unfold gapLen at hgap'
  have hlt_ge := gapStart_lt_gapEnd V t
  have hge_eq : gapEnd V t = gapStart V t + 1 := by omega
  by_cases ht_last : t.val + 1 < V.card
  · have hge_val : gapEnd V t = (outerIdx V ⟨t.val + 1, ht_last⟩).val := by
      unfold gapEnd; rw [dif_pos ht_last]
    have hs_val : s = ⟨t.val + 1, ht_last⟩ := by
      rw [← hs_eq]; apply Fin.ext; unfold finCycNext; dsimp only; exact Nat.mod_eq_of_lt ht_last
    have hov : (outerIdx V s).val = (outerIdx V t).val + 1 := by
      rw [hs_val, ← hge_val, hge_eq]; rfl
    change (finCycPrev (outerIdx V s)).val = (outerIdx V t).val
    simp only [finCycPrev]
    split_ifs <;> omega
  · have ht_top : t.val + 1 = V.card := by have := t.isLt; omega
    have hge_val : gapEnd V t = k + 1 := by unfold gapEnd; rw [dif_neg ht_last]
    have hs_zero : s = ⟨0, hr⟩ := by
      rw [← hs_eq]; apply Fin.ext; unfold finCycNext; dsimp only; rw [ht_top, Nat.mod_self]
    have hov0 : outerIdx V s = ⟨0, Nat.succ_pos k⟩ := by
      rw [hs_zero]; exact outerIdx_zero_eq_zero V h0
    have hot : (outerIdx V t).val = k := by
      change gapStart V t = k; omega
    change (finCycPrev (outerIdx V s)).val = (outerIdx V t).val
    rw [hov0, hot]
    simp only [finCycPrev]
    split_ifs <;> omega

private theorem finCycPrev_outerIdx_of_gap_pos {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (s : Fin V.card)
    (hgap : 0 < gapLen V (finCycPrev s)) :
    finCycPrev (outerIdx V s) =
      ⟨gapStart V (finCycPrev s) + 1 + (gapLen V (finCycPrev s) - 1), by
        have := gapEnd_le V (finCycPrev s); unfold gapLen at *; omega⟩ := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let t := finCycPrev s
  have hgap' : 0 < gapLen V t := hgap
  have hs_eq : finCycNext t = s := finCycNext_finCycPrev s
  apply Fin.ext
  change (finCycPrev (outerIdx V s)).val = gapStart V t + 1 + (gapLen V t - 1)
  by_cases ht_last : t.val + 1 < V.card
  · have hge_val : gapEnd V t = (outerIdx V ⟨t.val + 1, ht_last⟩).val := by
      unfold gapEnd; rw [dif_pos ht_last]
    have hs_val : s = ⟨t.val + 1, ht_last⟩ := by
      rw [← hs_eq]; apply Fin.ext; unfold finCycNext; dsimp only; exact Nat.mod_eq_of_lt ht_last
    have hov : (outerIdx V s).val = gapEnd V t := by rw [hs_val, hge_val]
    have hpos : 0 < (outerIdx V s).val := by have := gapStart_lt_gapEnd V t; omega
    simp only [finCycPrev, gapLen] at hgap' ⊢
    split_ifs <;> omega
  · have ht_top : t.val + 1 = V.card := by have := t.isLt; omega
    have hge_val : gapEnd V t = k + 1 := by unfold gapEnd; rw [dif_neg ht_last]
    have hs_zero : s = ⟨0, hr⟩ := by
      rw [← hs_eq]; apply Fin.ext; unfold finCycNext; dsimp only; rw [ht_top, Nat.mod_self]
    have hov0 : outerIdx V s = ⟨0, Nat.succ_pos k⟩ := by
      rw [hs_zero]; exact outerIdx_zero_eq_zero V h0
    rw [hov0]
    simp only [finCycPrev, gapLen] at hgap' ⊢
    split_ifs <;> omega

/-- Exact rank-1 edge-distribution identity on every `RootedCactus k`. -/
theorem nativeCactusCondFn_rank1_edge {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) :
    ∀ {k : ℕ} (T : RootedCactus k) (us ps qs : Fin k → ℝ → ℝ) (x₀ : ℝ),
      nativeCactusCondFn hl c T (fun i x => qs (finCycPrev i) x * us i x * ps i x) x₀ =
        nativeCactusCondFnEdge hl c (fun i x y => ps i x * qs i y) T us x₀
  | 0, RootedCactus.empty, _, _, _, _ => by simp [nativeCactusCondFn, nativeCactusCondFnEdge]
  | k + 1, RootedCactus.node V h0 children, us, ps, qs, x₀ => by
    unfold nativeCactusCondFn nativeCactusCondFnEdge
    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
    let xs : Fin V.card → ℝ :=
      fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
    dsimp only
    have hslot : ∀ s : Fin V.card,
        (qs (finCycPrev (outerIdx V s)) (xs s) * us (outerIdx V s) (xs s) * ps (outerIdx V s) (xs s)) *
          nativeCactusCondFn hl c (children (finCycPrev s))
            (gapSubfun V (fun i x => qs (finCycPrev i) x * us i x * ps i x) (finCycPrev s)) (xs s) =
        (ps (outerIdx V s) (xs s) * qs (outerIdx V (finCycPrev s)) (xs s)) *
          (us (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c
              (gapSubfun V (fun i x y => ps i x * qs i y) (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V us (finCycPrev s)) (xs s)) := by
      intro s
      let t := finCycPrev s
      by_cases hgap : gapLen V t = 0
      · have hprev := finCycPrev_outerIdx_of_gap_zero V h0 s hgap
        have hch : ∀ {g : ℕ} (hg : g = 0) (T' : RootedCactus g) (f' : Fin g → ℝ → ℝ)
            (K' : Fin g → ℝ → ℝ → ℝ) (x : ℝ),
            nativeCactusCondFn hl c T' f' x = 1 ∧ nativeCactusCondFnEdge hl c K' T' f' x = 1 := by
          intro g hg T' f' K' x; subst hg; cases T'; exact ⟨by simp [nativeCactusCondFn], rfl⟩
        have h1 := (hch hgap (children t)
          (gapSubfun V (fun i x => qs (finCycPrev i) x * us i x * ps i x) t)
          (gapSubfun V (fun i x y => ps i x * qs i y) t) (xs s)).1
        have h2 := (hch hgap (children t)
          (gapSubfun V us t)
          (gapSubfun V (fun i x y => ps i x * qs i y) t) (xs s)).2
        dsimp only [t] at hprev h1 h2
        rw [hprev, h1, h2]; ring
      · have hgpos : 0 < gapLen V t := Nat.pos_of_ne_zero hgap
        have hprev := finCycPrev_outerIdx_of_gap_pos V h0 s hgpos
        let gs_u := gapSubfun V us t
        let gs_p := gapSubfun V ps t
        let gs_q := gapSubfun V qs t
        let baseFn : Fin (gapLen V t) → ℝ → ℝ :=
          fun u x => if u.val = 0 then gs_u u x * gs_p u x else gs_q (finCycPrev u) x * gs_u u x * gs_p u x
        have hraw_eq : gapSubfun V (fun i x => qs (finCycPrev i) x * us i x * ps i x) t =
            fun u x => if u = ⟨0, hgpos⟩ then qs (outerIdx V t) x * baseFn u x else baseFn u x := by
          funext u x
          by_cases hu0 : u.val = 0
          · have hu_eq : u = ⟨0, hgpos⟩ := Fin.ext hu0
            rw [if_pos hu_eq]
            simp only [baseFn, hu0, ↓reduceIte, gapSubfun, gs_u, gs_p]
            have hcp : finCycPrev (⟨gapStart V t + 1 + 0, by
                have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) = outerIdx V t := by
              apply Fin.ext
              change (if gapStart V t + 1 + 0 = 0 then k + 1 - 1 else gapStart V t + 1 + 0 - 1) = (outerIdx V t).val
              have hne0 : gapStart V t + 1 + 0 ≠ 0 := by omega
              rw [if_neg hne0]
              change gapStart V t + 1 + 0 - 1 = gapStart V t
              omega
            rw [hcp]; ring
          · have hu_ne : u ≠ ⟨0, hgpos⟩ := fun h => hu0 (congrArg Fin.val h)
            rw [if_neg hu_ne]
            simp only [baseFn, hu0, ↓reduceIte, gapSubfun, gs_u, gs_p, gs_q]
            have hcp : finCycPrev (⟨gapStart V t + 1 + u.val, by
                have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) =
                ⟨gapStart V t + 1 + (finCycPrev u).val, by
                  have := gapEnd_le V t; have := (finCycPrev u).isLt; unfold gapLen at *; omega⟩ := by
              apply Fin.ext
              simp only [finCycPrev]
              split_ifs <;> omega
            rw [hcp]
        have hshifted_eq : (fun u x => gs_q (finCycPrev u) x * gs_u u x * gs_p u x) =
            fun u x => if u = ⟨0, hgpos⟩ then qs (finCycPrev (outerIdx V s)) x * baseFn u x else baseFn u x := by
          funext u x
          by_cases hu0 : u.val = 0
          · have hu_eq : u = ⟨0, hgpos⟩ := Fin.ext hu0
            rw [if_pos hu_eq]
            simp only [baseFn, hu0, ↓reduceIte, gs_q, gapSubfun]
            have hcp0 : (finCycPrev u).val = gapLen V t - 1 := by
              simp only [finCycPrev, hu0, ↓reduceIte]
            have hidx_eq : (⟨gapStart V t + 1 + (finCycPrev u).val, by
                have := gapEnd_le V t; have := (finCycPrev u).isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) =
                finCycPrev (outerIdx V s) := by
              rw [hprev]; exact Fin.ext (by dsimp only; rw [hcp0])
            rw [hidx_eq]; ring
          · have hu_ne : u ≠ ⟨0, hgpos⟩ := fun h => hu0 (congrArg Fin.val h)
            rw [if_neg hu_ne]
            simp only [baseFn, hu0, ↓reduceIte]
        have hmul0 : ∀ {g : ℕ} (hg : 0 < g) (T' : RootedCactus g) (f' : Fin g → ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ),
            nativeCactusCondFn hl c T' (fun i y => if i = ⟨0, hg⟩ then m y * f' i y else f' i y) x =
              m x * nativeCactusCondFn hl c T' f' x := by
          intro g hg T' f' m x
          cases g with
          | zero => omega
          | succ g' =>
            have hfun_eq : (fun i y => if i = (⟨0, hg⟩ : Fin (g' + 1)) then m y * f' i y else f' i y) =
                (fun i y => if i = 0 then m y * f' 0 y else f' i y) := by
              funext i y
              by_cases hi : i = 0
              · subst hi; simp
              · simp [hi]
            rw [hfun_eq]
            exact nativeCactusCondFn_mul_slot0 hl c T' f' m x
        have h1 := hmul0 hgpos (children t) baseFn (qs (outerIdx V t)) (xs s)
        have h2 := hmul0 hgpos (children t) baseFn (qs (finCycPrev (outerIdx V s))) (xs s)
        have hih := nativeCactusCondFn_rank1_edge hl c (children t) gs_u gs_p gs_q (xs s)
        rw [hshifted_eq, h2] at hih
        change (qs (finCycPrev (outerIdx V s)) (xs s) * us (outerIdx V s) (xs s) * ps (outerIdx V s) (xs s)) *
            nativeCactusCondFn hl c (children t)
              (gapSubfun V (fun i x => qs (finCycPrev i) x * us i x * ps i x) t) (xs s) =
          (ps (outerIdx V s) (xs s) * qs (outerIdx V t) (xs s)) *
            (us (outerIdx V s) (xs s) *
              nativeCactusCondFnEdge hl c (gapSubfun V (fun i x y => ps i x * qs i y) t)
                (children t) gs_u (xs s))
        rw [hraw_eq, h1]
        have hgapK : gapSubfun V (fun i x y => ps i x * qs i y) t = fun u x y => gs_p u x * gs_q u y := rfl
        rw [hgapK, ← hih]; ring
    have hprod_eq :
        (∏ s : Fin V.card,
          (qs (finCycPrev (outerIdx V s)) (xs s) * us (outerIdx V s) (xs s) * ps (outerIdx V s) (xs s)) *
            nativeCactusCondFn hl c (children (finCycPrev s))
              (gapSubfun V (fun i x => qs (finCycPrev i) x * us i x * ps i x) (finCycPrev s)) (xs s)) =
        (∏ s : Fin V.card, ps (outerIdx V s) (xs s) * qs (outerIdx V s) (xs (finCycNext s))) *
          (∏ s : Fin V.card, us (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V (fun i x y => ps i x * qs i y) (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V us (finCycPrev s)) (xs s)) := by
      simp_rw [hslot, Finset.prod_mul_distrib]
      congr 1
      have hq_shift : (∏ s : Fin V.card, qs (outerIdx V (finCycPrev s)) (xs s)) =
          ∏ s : Fin V.card, qs (outerIdx V s) (xs (finCycNext s)) := by
        refine Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_
        simp [finCycEquiv, finCycNext_finCycPrev]
      rw [hq_shift]
    rw [hprod_eq]; ring

/-- Continuity of `nativeCactusCondFnEdge` on `[-a, a]` when `c`, `Ks`, `fs` are continuous. -/
theorem nativeCactusCondFnEdge_continuousOn {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hc_cont : ∀ r, ContinuousOn c (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ∀ {k : ℕ} (T : RootedCactus k) (Ks : Fin k → ℝ → ℝ → ℝ) (fs : Fin k → ℝ → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × ℝ => Ks i p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      (∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      ContinuousOn (nativeCactusCondFnEdge hl c Ks T fs)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  intro k T
  induction T with
  | empty => intro _ _ _ _; exact continuousOn_const
  | @node k' V h0 children ih =>
    intro Ks fs hKs hfs
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ => (qLaw hl : Measure ℝ)
    let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
    let F : ℝ → (Fin (V.card - 1) → ℝ) → ℝ := fun x₀ ys =>
      let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
      c xs *
        (∏ s : Fin V.card, Ks (outerIdx V s) (xs s) (xs (finCycNext s))) *
        ∏ s : Fin V.card,
          fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V Ks (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)
    have hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ Kpi) := by
      let coord (s : Fin V.card) : ℝ × (Fin (V.card - 1) → ℝ) → ℝ :=
        fun p => if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by have := s.isLt; omega⟩
      have hcoord_c : ∀ s : Fin V.card, ContinuousOn (coord s) (I ×ˢ Kpi) := fun s => by
        dsimp only [coord]; split_ifs
        · exact continuous_fst.continuousOn
        · exact ((continuous_apply _).comp continuous_snd).continuousOn
      have hcoord_m : ∀ s : Fin V.card, Set.MapsTo (coord s) (I ×ˢ Kpi) I := fun s p hp => by
        dsimp only [coord]; split_ifs
        · exact hp.1
        · exact hp.2 _ (Set.mem_univ _)
      exact ((hc_cont V.card).comp (continuousOn_pi.mpr hcoord_c) (fun _ hp s _ => hcoord_m s hp) |>.mul
        (continuousOn_finset_prod Finset.univ fun s _ =>
          (hKs (outerIdx V s)).comp ((hcoord_c s).prodMk (hcoord_c (finCycNext s)))
            (fun _ hp => ⟨hcoord_m s hp, hcoord_m (finCycNext s) hp⟩))).mul
        (continuousOn_finset_prod Finset.univ fun s _ =>
          ((hfs (outerIdx V s)).comp (hcoord_c s) (hcoord_m s)).mul
            ((ih (finCycPrev s) _ _ (fun _ => hKs _) (fun _ => hfs _)).comp (hcoord_c s) (hcoord_m s)))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).exists_bound_of_continuousOn hF_cont
    have hae_Kpi : ∀ᵐ ys ∂μ', ys ∈ Kpi := ae_pi_mem_Icc hl (V.card - 1)
    intro x₀ hx₀
    rw [ContinuousWithinAt]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (qLaw_pi_integrable_of_continuousOn hl
        (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun ys hys => ⟨hx, hys⟩))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [hae_Kpi] with ys hys
      exact hM (x, ys) ⟨hx, hys⟩
    · exact integrable_const M
    · filter_upwards [hae_Kpi] with ys hys
      exact (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hys⟩)) x₀ hx₀

theorem nativeCactusCondFnEdge_update_add {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hc_cont : ∀ r, ContinuousOn c (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ∀ {k : ℕ} (T : RootedCactus k) (Ks : Fin k → ℝ → ℝ → ℝ) (fs : Fin k → ℝ → ℝ)
      (i₀ : Fin k) (K₁ K₂ : ℝ → ℝ → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × ℝ => Ks i p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      ContinuousOn (fun p : ℝ × ℝ => K₁ p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      ContinuousOn (fun p : ℝ × ℝ => K₂ p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      (∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        nativeCactusCondFnEdge hl c (Function.update Ks i₀ (fun x y => K₁ x y + K₂ x y)) T fs x₀ =
          nativeCactusCondFnEdge hl c (Function.update Ks i₀ K₁) T fs x₀ +
          nativeCactusCondFnEdge hl c (Function.update Ks i₀ K₂) T fs x₀ := by
  intro k T
  induction T with
  | empty => intro _ _ i₀; exact Fin.elim0 i₀
  | @node k' V h0 children ih =>
    intro Ks fs i₀ K₁ K₂ hKs hK₁ hK₂ hfs x₀ hx₀
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ => (qLaw hl : Measure ℝ)
    let K12 := Function.update Ks i₀ (fun x y => K₁ x y + K₂ x y)
    let KA := Function.update Ks i₀ K₁
    let KB := Function.update Ks i₀ K₂
    have hKA_c : ∀ i, ContinuousOn (fun p : ℝ × ℝ => KA i p.1 p.2) (I ×ˢ I) := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [KA, Function.update_self]; exact hK₁
      · simp only [KA, Function.update_of_ne hi]; exact hKs i
    have hKB_c : ∀ i, ContinuousOn (fun p : ℝ × ℝ => KB i p.1 p.2) (I ×ˢ I) := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [KB, Function.update_self]; exact hK₂
      · simp only [KB, Function.update_of_ne hi]; exact hKs i
    have hint_node : ∀ (K' : Fin (k' + 1) → ℝ → ℝ → ℝ),
        (∀ i, ContinuousOn (fun p : ℝ × ℝ => K' i p.1 p.2) (I ×ˢ I)) →
        Integrable (fun ys : Fin (V.card - 1) → ℝ =>
          let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
          c xs * (∏ s : Fin V.card, K' (outerIdx V s) (xs s) (xs (finCycNext s))) *
            ∏ s : Fin V.card, fs (outerIdx V s) (xs s) *
              nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s))
                (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)) μ' := by
      intro K' hK'
      let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
      let coord (s : Fin V.card) : (Fin (V.card - 1) → ℝ) → ℝ :=
        fun ys => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
      have hcoord_c : ∀ s : Fin V.card, ContinuousOn (coord s) Kpi := fun s => by
        dsimp only [coord]; split_ifs
        · exact continuousOn_const
        · exact (continuous_apply _).continuousOn
      have hcoord_m : ∀ s : Fin V.card, Set.MapsTo (coord s) Kpi I := fun s ys hys => by
        dsimp only [coord]; split_ifs
        · exact hx₀
        · exact hys _ (Set.mem_univ _)
      refine qLaw_pi_integrable_of_continuousOn hl (((hc_cont V.card).comp (continuousOn_pi.mpr hcoord_c)
          (fun _ hys s _ => hcoord_m s hys)).mul
        (continuousOn_finset_prod Finset.univ fun s _ =>
          (hK' (outerIdx V s)).comp ((hcoord_c s).prodMk (hcoord_c (finCycNext s)))
            (fun _ hys => ⟨hcoord_m s hys, hcoord_m (finCycNext s) hys⟩)) |>.mul
        (continuousOn_finset_prod Finset.univ fun s _ =>
          ((hfs (outerIdx V s)).comp (hcoord_c s) (hcoord_m s)).mul
            ((nativeCactusCondFnEdge_continuousOn hl c hc_cont (children (finCycPrev s)) _ _
              (fun _ => hK' _) (fun _ => hfs _)).comp (hcoord_c s) (hcoord_m s))))
    simp only [nativeCactusCondFnEdge]
    rw [← integral_add (hint_node KA hKA_c) (hint_node KB hKB_c)]
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
    let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
    have hxs_I : ∀ s : Fin V.card, xs s ∈ I := fun s => by
      dsimp only [xs]; split_ifs
      · exact hx₀
      · exact hys _ (Set.mem_univ _)
    by_cases hiV : i₀ ∈ V
    · obtain ⟨s₀, hs₀⟩ := exists_outerIdx_of_mem V hiV
      have hgap_eq : ∀ (K' : Fin (k' + 1) → ℝ → ℝ → ℝ),
          (∀ i, i ≠ i₀ → K' i = Ks i) →
          ∀ t : Fin V.card, gapSubfun V K' t = gapSubfun V Ks t := by
        intro K' hK' t; funext u
        refine hK' _ fun hEq => ?_
        have hmem : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k' + 1)) ∈ V :=
          hEq ▸ hiV
        obtain ⟨s', hs'⟩ := exists_outerIdx_of_mem V hmem
        have hv1 : gapStart V t < (outerIdx V s').val := by
          have := congrArg Fin.val hs'; dsimp only at this; omega
        have hv2 : (outerIdx V s').val < gapEnd V t := by
          have hval : (outerIdx V s').val = gapStart V t + 1 + u.val := by
            have := congrArg Fin.val hs'; exact this
          have hlt_ge := gapStart_lt_gapEnd V t
          have hu_lt := u.isLt; unfold gapLen at hu_lt; omega
        have hts' : t < s' := (outerIdx_strictMono V).lt_iff_lt.mp hv1
        have hlt_card : t.val + 1 < V.card := by have := s'.isLt; omega
        have hge_val : gapEnd V t = (outerIdx V ⟨t.val + 1, hlt_card⟩).val := by
          unfold gapEnd; rw [dif_pos hlt_card]
        have hle_s' : (outerIdx V ⟨t.val + 1, hlt_card⟩).val ≤ (outerIdx V s').val :=
          (outerIdx_strictMono V).monotone (show (⟨t.val + 1, hlt_card⟩ : Fin V.card) ≤ s' from hts')
        omega
      have hrest : ∀ K' : Fin (k' + 1) → ℝ → ℝ → ℝ,
          (∏ s : Fin V.card, K' (outerIdx V s) (xs s) (xs (finCycNext s))) =
          K' (outerIdx V s₀) (xs s₀) (xs (finCycNext s₀)) *
            ∏ s ∈ Finset.univ.erase s₀, K' (outerIdx V s) (xs s) (xs (finCycNext s)) :=
        fun K' => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)).symm
      have herase : ∀ (K' : Fin (k' + 1) → ℝ → ℝ → ℝ),
          (∀ i, i ≠ i₀ → K' i = Ks i) →
          (∏ s ∈ Finset.univ.erase s₀, K' (outerIdx V s) (xs s) (xs (finCycNext s))) =
          ∏ s ∈ Finset.univ.erase s₀, Ks (outerIdx V s) (xs s) (xs (finCycNext s)) := by
        intro K' hK'
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : outerIdx V s ≠ i₀ := fun h =>
          (Finset.ne_of_mem_erase hs) ((outerIdx_strictMono V).injective (h.trans hs₀.symm))
        rw [hK' _ hne]
      dsimp only
      rw [hrest K12, hrest KA, hrest KB,
        herase K12 (fun _ h => Function.update_of_ne h _ _),
        herase KA (fun _ h => Function.update_of_ne h _ _),
        herase KB (fun _ h => Function.update_of_ne h _ _),
        hs₀]
      simp only [K12, KA, KB, Function.update_self,
        hgap_eq K12 (fun _ h => Function.update_of_ne h _ _),
        hgap_eq KA (fun _ h => Function.update_of_ne h _ _),
        hgap_eq KB (fun _ h => Function.update_of_ne h _ _)]
      ring
    · obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_gap_of_not_mem V h0 hiV
      have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let s₀ : Fin V.card := finCycNext t₀
      have hprev_s₀ : finCycPrev s₀ = t₀ := finCycPrev_finCycNext t₀
      let u₀ : Fin (gapLen V t₀) := ⟨i₀.val - gapStart V t₀ - 1, by unfold gapLen; omega⟩
      have houter_ne : ∀ s : Fin V.card, outerIdx V s ≠ i₀ := fun s h => hiV (h ▸ outerIdx_mem V s)
      have hgap_t₀ : ∀ (K' : ℝ → ℝ → ℝ),
          gapSubfun V (Function.update Ks i₀ K') t₀ = Function.update (gapSubfun V Ks t₀) u₀ K' := by
        intro K'; funext u
        by_cases hu : u = u₀
        · subst hu; unfold gapSubfun
          rw [show (⟨gapStart V t₀ + 1 + u₀.val, by have := gapEnd_le V t₀; have := u₀.isLt; unfold gapLen at *; omega⟩ : Fin (k' + 1)) = i₀ from
              Fin.ext (by dsimp only [u₀]; omega),
            Function.update_self, Function.update_self]
        · have hidx : (⟨gapStart V t₀ + 1 + u.val, by have := gapEnd_le V t₀; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k' + 1)) ≠ i₀ := by
            intro hEq; apply hu; apply Fin.ext
            have hval : gapStart V t₀ + 1 + u.val = i₀.val := congrArg Fin.val hEq
            change u.val = i₀.val - gapStart V t₀ - 1; omega
          unfold gapSubfun; rw [Function.update_of_ne hidx, Function.update_of_ne hu]
      have hgap_other : ∀ (K' : ℝ → ℝ → ℝ) (t : Fin V.card), t ≠ t₀ →
          gapSubfun V (Function.update Ks i₀ K') t = gapSubfun V Ks t := by
        intro K' t ht; funext u
        have hidx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k' + 1)) ≠ i₀ := by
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
        unfold gapSubfun; exact Function.update_of_ne hidx _ _
      have hK_outer : ∀ (K' : ℝ → ℝ → ℝ),
          (∏ s : Fin V.card, Function.update Ks i₀ K' (outerIdx V s) (xs s) (xs (finCycNext s))) =
          ∏ s : Fin V.card, Ks (outerIdx V s) (xs s) (xs (finCycNext s)) := fun K' =>
        Finset.prod_congr rfl fun s _ => by rw [Function.update_of_ne (houter_ne s)]
      have hrest : ∀ K' : Fin (k' + 1) → ℝ → ℝ → ℝ,
          (∏ s : Fin V.card, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)) =
          (fs (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s₀))
              (children (finCycPrev s₀)) (gapSubfun V fs (finCycPrev s₀)) (xs s₀)) *
          ∏ s ∈ Finset.univ.erase s₀, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s) :=
        fun K' => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)).symm
      have herase : ∀ (K' : ℝ → ℝ → ℝ),
          (∏ s ∈ Finset.univ.erase s₀, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V (Function.update Ks i₀ K') (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)) =
          ∏ s ∈ Finset.univ.erase s₀, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V Ks (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s) := by
        intro K'; refine Finset.prod_congr rfl fun s hs => ?_
        have hne : finCycPrev s ≠ t₀ := fun h =>
          (Finset.ne_of_mem_erase hs) (by rw [← finCycNext_finCycPrev s, h])
        rw [hgap_other K' (finCycPrev s) hne]
      have hih_s₀ :
          nativeCactusCondFnEdge hl c (gapSubfun V K12 (finCycPrev s₀))
            (children (finCycPrev s₀)) (gapSubfun V fs (finCycPrev s₀)) (xs s₀) =
          nativeCactusCondFnEdge hl c (gapSubfun V KA (finCycPrev s₀))
            (children (finCycPrev s₀)) (gapSubfun V fs (finCycPrev s₀)) (xs s₀) +
          nativeCactusCondFnEdge hl c (gapSubfun V KB (finCycPrev s₀))
            (children (finCycPrev s₀)) (gapSubfun V fs (finCycPrev s₀)) (xs s₀) := by
        rw [hprev_s₀, hgap_t₀, hgap_t₀, hgap_t₀]
        exact ih t₀ (gapSubfun V Ks t₀) (gapSubfun V fs t₀) u₀ K₁ K₂
          (fun _ => hKs _) hK₁ hK₂ (fun _ => hfs _) (xs s₀) (hxs_I s₀)
      dsimp only
      rw [hK_outer, hK_outer, hK_outer, hrest K12, hrest KA, hrest KB,
        herase, herase, herase, hih_s₀]
      ring

theorem nativeCactusCondFnEdge_update_zero {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ) :
    ∀ {k : ℕ} (T : RootedCactus k) (Ks : Fin k → ℝ → ℝ → ℝ) (fs : Fin k → ℝ → ℝ)
      (i₀ : Fin k) (x₀ : ℝ),
      nativeCactusCondFnEdge hl c (Function.update Ks i₀ (fun _ _ => 0)) T fs x₀ = 0
  | 0, RootedCactus.empty, _, _, i₀, _ => Fin.elim0 i₀
  | k + 1, RootedCactus.node V h0 children, Ks, fs, i₀, x₀ => by
    unfold nativeCactusCondFnEdge
    have hz : ∀ ys : Fin (V.card - 1) → ℝ,
        (let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
        c xs * (∏ s : Fin V.card, Function.update Ks i₀ (fun _ _ => 0) (outerIdx V s) (xs s) (xs (finCycNext s))) *
          ∏ s : Fin V.card, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V (Function.update Ks i₀ (fun _ _ => 0)) (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)) = 0 := by
      intro ys
      let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
      dsimp only
      by_cases hiV : i₀ ∈ V
      · obtain ⟨s₀, hs₀⟩ := exists_outerIdx_of_mem V hiV
        have hp0 : (∏ s : Fin V.card, Function.update Ks i₀ (fun _ _ => 0) (outerIdx V s) (xs s) (xs (finCycNext s))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hs₀, Function.update_self])
        rw [hp0, mul_zero, zero_mul]
      · obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_gap_of_not_mem V h0 hiV
        let s₀ : Fin V.card := finCycNext t₀
        have hprev_s₀ : finCycPrev s₀ = t₀ := finCycPrev_finCycNext t₀
        let u₀ : Fin (gapLen V t₀) := ⟨i₀.val - gapStart V t₀ - 1, by unfold gapLen; omega⟩
        have hgap_t₀ : gapSubfun V (Function.update Ks i₀ (fun _ _ => 0)) t₀ =
            Function.update (gapSubfun V Ks t₀) u₀ (fun _ _ => 0) := by
          funext u
          by_cases hu : u = u₀
          · subst hu; unfold gapSubfun
            rw [show (⟨gapStart V t₀ + 1 + u₀.val, by have := gapEnd_le V t₀; have := u₀.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) = i₀ from
                Fin.ext (by dsimp only [u₀]; omega), Function.update_self, Function.update_self]
          · have hidx : (⟨gapStart V t₀ + 1 + u.val, by have := gapEnd_le V t₀; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
              intro hEq; apply hu; apply Fin.ext
              have hval : gapStart V t₀ + 1 + u.val = i₀.val := congrArg Fin.val hEq
              change u.val = i₀.val - gapStart V t₀ - 1; omega
            unfold gapSubfun; rw [Function.update_of_ne hidx, Function.update_of_ne hu]
        have hp0 : (∏ s : Fin V.card, fs (outerIdx V s) (xs s) *
            nativeCactusCondFnEdge hl c (gapSubfun V (Function.update Ks i₀ (fun _ _ => 0)) (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xs s)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
          rw [hprev_s₀, hgap_t₀, nativeCactusCondFnEdge_update_zero hl c (children t₀) _ _ u₀, mul_zero]
        rw [hp0, mul_zero]
    simp_rw [hz, integral_zero]

private theorem nativeCactusValEdge_sum_sepKernel {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hc_cont : ∀ r, ContinuousOn c (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    {k : ℕ} (T : RootedCactus k) (P : Fin k → SepKernel) (fs : Fin k → ℝ → ℝ)
    (hfs : ∀ i, ContinuousOn (fs i) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    nativeCactusValEdge hl c (fun i => sepPolyEval (P i)) T fs =
      ∑ idx : (∀ i : Fin k, Fin (P i).length),
        nativeCactusValEdge hl c
          (fun i x y => ((P i).get (idx i)).1.eval x * ((P i).get (idx i)).2.eval y) T fs := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hstep : ∀ (j : ℕ) (hj : j ≤ k) (Ks : Fin k → ℝ → ℝ → ℝ),
      (∀ i : Fin k, ContinuousOn (fun p : ℝ × ℝ => Ks i p.1 p.2) (I ×ˢ I)) →
      (∀ i : Fin k, i.val < j → Ks i = sepPolyEval (P i)) →
      nativeCactusValEdge hl c Ks T fs =
        ∑ idx : (∀ i : Fin j, Fin (P ⟨i.val, lt_of_lt_of_le i.isLt hj⟩).length),
          nativeCactusValEdge hl c
            (fun i x y =>
              if hi : i.val < j then
                ((P i).get (idx ⟨i.val, hi⟩)).1.eval x * ((P i).get (idx ⟨i.val, hi⟩)).2.eval y
              else Ks i x y) T fs := by
    intro j
    induction j with
    | zero =>
      intro _ Ks _ _
      rw [Fintype.sum_unique]
      exact congrArg (fun K' => nativeCactusValEdge hl c K' T fs) (by funext i x y; simp)
    | succ r ihr =>
      intro hrle Ks hKs_c hKs_eq
      let i₀ : Fin k := ⟨r, hrle⟩
      have hList_sum : ∀ (L : SepKernel) (K₀ : Fin k → ℝ → ℝ → ℝ),
          (∀ i, ContinuousOn (fun p : ℝ × ℝ => K₀ i p.1 p.2) (I ×ˢ I)) →
          nativeCactusValEdge hl c (Function.update K₀ i₀ (sepPolyEval L)) T fs =
            ∑ m : Fin L.length,
              nativeCactusValEdge hl c
                (Function.update K₀ i₀ (fun x y => (L.get m).1.eval x * (L.get m).2.eval y)) T fs := by
        intro L
        induction L with
        | nil =>
          intro K₀ _
          simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
          have hz : sepPolyEval [] = fun _ _ => 0 := rfl
          rw [hz]; unfold nativeCactusValEdge
          simp_rw [nativeCactusCondFnEdge_update_zero hl c T K₀ fs i₀, integral_zero]
        | cons pq rest ihL =>
          intro K₀ hK₀_c
          have hcons_eq : sepPolyEval (pq :: rest) =
              fun x y => (pq.1.eval x * pq.2.eval y) + sepPolyEval rest x y := by
            funext x y; simp [sepPolyEval]
          rw [hcons_eq]
          have hadd_val :
              nativeCactusValEdge hl c
                (Function.update K₀ i₀ (fun x y => (pq.1.eval x * pq.2.eval y) + sepPolyEval rest x y)) T fs =
              nativeCactusValEdge hl c (Function.update K₀ i₀ (fun x y => pq.1.eval x * pq.2.eval y)) T fs +
              nativeCactusValEdge hl c (Function.update K₀ i₀ (sepPolyEval rest)) T fs := by
            unfold nativeCactusValEdge
            have hK1_c : ContinuousOn (fun p : ℝ × ℝ => pq.1.eval p.1 * pq.2.eval p.2) (I ×ˢ I) :=
              ((pq.1.continuous.comp continuous_fst).mul (pq.2.continuous.comp continuous_snd)).continuousOn
            have hK2_c : ContinuousOn (fun p : ℝ × ℝ => sepPolyEval rest p.1 p.2) (I ×ˢ I) :=
              (sepPolyEval_continuous rest).continuousOn
            have hint1 : Integrable (nativeCactusCondFnEdge hl c
                (Function.update K₀ i₀ (fun x y => pq.1.eval x * pq.2.eval y)) T fs) (qLaw hl : Measure ℝ) :=
              qLaw_integrable_of_continuousOn hl (nativeCactusCondFnEdge_continuousOn hl c hc_cont T _ fs
                (fun i => by
                  by_cases h : i = i₀
                  · subst h; simp only [Function.update_self]; exact hK1_c
                  · simp only [Function.update_of_ne h]; exact hK₀_c i) hfs)
            have hint2 : Integrable (nativeCactusCondFnEdge hl c
                (Function.update K₀ i₀ (sepPolyEval rest)) T fs) (qLaw hl : Measure ℝ) :=
              qLaw_integrable_of_continuousOn hl (nativeCactusCondFnEdge_continuousOn hl c hc_cont T _ fs
                (fun i => by
                  by_cases h : i = i₀
                  · subst h; simp only [Function.update_self]; exact hK2_c
                  · simp only [Function.update_of_ne h]; exact hK₀_c i) hfs)
            rw [← integral_add hint1 hint2]
            refine integral_congr_ae ?_
            filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
            exact nativeCactusCondFnEdge_update_add hl c hc_cont T K₀ fs i₀ _ _ hK₀_c hK1_c hK2_c hfs x₀ hx₀
          rw [hadd_val, ihL K₀ hK₀_c]
          symm
          change (∑ m : Fin (rest.length + 1),
            nativeCactusValEdge hl c
              (Function.update K₀ i₀ fun x y => ((pq :: rest).get m).1.eval x * ((pq :: rest).get m).2.eval y) T fs) = _
          rw [Fin.sum_univ_succ]
          rfl
      have hupd_self : Function.update Ks i₀ (sepPolyEval (P i₀)) = Ks := by
        rw [← hKs_eq i₀ (Nat.lt_succ_self r)]; exact Function.update_eq_self i₀ Ks
      rw [← hupd_self, hList_sum (P i₀) Ks hKs_c]
      have hterm : ∀ m : Fin (P i₀).length,
          nativeCactusValEdge hl c
            (Function.update Ks i₀ (fun x y => ((P i₀).get m).1.eval x * ((P i₀).get m).2.eval y)) T fs =
          ∑ idx : (∀ i : Fin r, Fin (P ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hrle)⟩).length),
            nativeCactusValEdge hl c
              (fun i x y =>
                if hi : i.val < r + 1 then
                  if hr' : i.val < r then
                    ((P i).get (idx ⟨i.val, hr'⟩)).1.eval x * ((P i).get (idx ⟨i.val, hr'⟩)).2.eval y
                  else
                    ((P i₀).get m).1.eval x * ((P i₀).get m).2.eval y
                else Ks i x y) T fs := by
        intro m
        have hKm_c : ∀ i : Fin k, ContinuousOn (fun p : ℝ × ℝ =>
            Function.update Ks i₀ (fun x y => ((P i₀).get m).1.eval x * ((P i₀).get m).2.eval y) i p.1 p.2) (I ×ˢ I) := by
          intro i; by_cases h : i = i₀
          · subst h; simp only [Function.update_self]
            exact ((((P i₀).get m).1.continuous.comp continuous_fst).mul
              (((P i₀).get m).2.continuous.comp continuous_snd)).continuousOn
          · simp only [Function.update_of_ne h]; exact hKs_c i
        have hKm_eq : ∀ i : Fin k, i.val < r →
            Function.update Ks i₀ (fun x y => ((P i₀).get m).1.eval x * ((P i₀).get m).2.eval y) i = sepPolyEval (P i) := by
          intro i hir
          have hne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega
          rw [Function.update_of_ne hne]
          exact hKs_eq i (Nat.lt_succ_of_lt hir)
        rw [ihr (Nat.le_of_succ_le hrle) _ hKm_c hKm_eq]
        refine Finset.sum_congr rfl fun idx _ => ?_
        congr 1; funext i x y
        by_cases hr' : i.val < r
        · rw [dif_pos hr', dif_pos (Nat.lt_succ_of_lt hr'), dif_pos hr']
        · rw [dif_neg hr']
          by_cases hr1 : i.val < r + 1
          · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
            rw [dif_pos hr1, dif_neg hr', hi_eq, Function.update_self]
          · have hi_ne : i ≠ i₀ := fun h => hr1 (by have := congrArg Fin.val h; dsimp [i₀] at this; omega)
            rw [dif_neg hr1, Function.update_of_ne hi_ne]
      simp_rw [hterm]
      let eSnoc : (Fin (P i₀).length × (∀ i : Fin r, Fin (P ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hrle)⟩).length)) ≃
          (∀ i : Fin (r + 1), Fin (P ⟨i.val, lt_of_lt_of_le i.isLt hrle⟩).length) :=
        { toFun := fun p i =>
            if hi : i.val < r then p.2 ⟨i.val, hi⟩
            else cast (congrArg (fun x : Fin k => Fin (P x).length) (Fin.ext (by dsimp [i₀]; have := i.isLt; omega))) p.1
          invFun := fun f =>
            (cast (congrArg (fun x : Fin k => Fin (P x).length) (Fin.ext rfl)) (f ⟨r, Nat.lt_succ_self r⟩),
             fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          left_inv := fun ⟨m, g⟩ => by
            ext
            · simp [i₀]
            · next i => simp [i.isLt]
          right_inv := fun f => by
            funext i
            by_cases hi : i.val < r
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have hir : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
              subst hir; rfl }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eSnoc _ _ fun ⟨m, idx⟩ => ?_
      congr 1; funext i x y
      by_cases hi : i.val < r + 1
      · rw [dif_pos hi, dif_pos hi]
        by_cases hr' : i.val < r
        · rw [dif_pos hr']; simp [eSnoc, hr']
        · rw [dif_neg hr']
          have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hi_eq
          have he : eSnoc (m, idx) ⟨r, hi⟩ = m := by simp [eSnoc, i₀]
          rw [he]
      · rw [dif_neg hi, dif_neg hi, hupd_self]
  rw [hstep k le_rfl (fun i => sepPolyEval (P i))
    (fun i => (sepPolyEval_continuous (P i)).continuousOn) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun idx _ =>
    congrArg (fun K' => nativeCactusValEdge hl c K' T fs) (by funext i x y; rw [dif_pos i.isLt])

private theorem list_sum_expandSepTerms_pi {k : ℕ} (us : Fin k → Polynomial ℝ) (P : Fin k → SepKernel)
    (F : List (Polynomial ℝ × Polynomial ℝ) → ℝ) :
    ((expandSepTerms (List.ofFn fun i : Fin k => (us i, P i))).map F).sum =
      ∑ idx : (∀ i : Fin k, Fin (P i).length),
        F (List.ofFn fun i : Fin k => (us i * ((P i).get (idx i)).1, ((P i).get (idx i)).2)) := by
  induction k generalizing F with
  | zero =>
    simp only [List.ofFn_zero, expandSepTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Fintype.sum_unique]
  | succ m ihm =>
    rw [List.ofFn_succ, expandSepTerms]
    have hflat : ∀ (L : List (Polynomial ℝ × Polynomial ℝ))
        (G : Polynomial ℝ × Polynomial ℝ → List (List (Polynomial ℝ × Polynomial ℝ))),
        ((L.flatMap G).map F).sum = ∑ j : Fin L.length, ((G (L.get j)).map F).sum := by
      intro L G
      induction L with
      | nil => simp
      | cons a rest ihL =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append]
        rw [ihL]
        symm
        change (∑ j : Fin (rest.length + 1), ((G ((a :: rest).get j)).map F).sum) = _
        rw [Fin.sum_univ_succ]
        rfl
    rw [hflat]
    let eCons : (Fin (P 0).length × (∀ i : Fin m, Fin (P i.succ).length)) ≃
        (∀ i : Fin (m + 1), Fin (P i).length) :=
      Fin.consEquiv (fun i : Fin (m + 1) => Fin (P i).length)
    rw [← eCons.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hrec := ihm (fun i => us i.succ) (fun i => P i.succ)
      (fun tail => F ((us 0 * ((P 0).get j₀).1, ((P 0).get j₀).2) :: tail))
    rw [hrec]
    refine Finset.sum_congr rfl fun tailIdx _ => ?_
    congr 1
    rw [List.ofFn_succ]; simp [eCons]

private theorem cycleSepChoice_ofFn {k : ℕ} (a b : Fin k → Polynomial ℝ) :
    cycleSepChoice (List.ofFn fun i : Fin k => (a i, b i)) =
      List.ofFn fun i : Fin k => b (finCycPrev i) * a i := by
  cases k with
  | zero => simp [cycleSepChoice]
  | succ m =>
    have hgo : ∀ (n : ℕ) (prevB : Polynomial ℝ) (a' b' : Fin n → Polynomial ℝ),
        cycleSepChoice.go prevB (List.ofFn fun i : Fin n => (a' i, b' i)) =
          (List.ofFn fun i : Fin n =>
              (if h : i.val = 0 then prevB else b' ⟨i.val - 1, by have := i.isLt; omega⟩) * a' i,
           if h : 0 < n then b' ⟨n - 1, by omega⟩ else prevB) := by
      intro n
      induction n with
      | zero => intro prevB _ _; simp [cycleSepChoice.go]
      | succ r ihr =>
        intro prevB a' b'
        rw [List.ofFn_succ, cycleSepChoice.go, ihr (b' 0) (fun i => a' i.succ) (fun i => b' i.succ)]
        dsimp only
        refine Prod.ext ?_ ?_
        · rw [List.ofFn_succ]; simp only [Fin.val_zero]; congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          cases i with
          | zero => simp
          | succ i' => simp
        · cases r with
          | zero => simp
          | succ r' => simp
    rw [List.ofFn_succ, cycleSepChoice, hgo m (b 0) (fun i => a i.succ) (fun i => b i.succ)]
    dsimp only
    rw [List.ofFn_succ]
    refine congrArg₂ List.cons ?_ ?_
    · congr 1
      cases m with
      | zero => simp [finCycPrev]
      | succ m' =>
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg b (Fin.ext (by simp [finCycPrev]))
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]
      congr 1
      cases i with
      | zero =>
        simp only [↓reduceDIte]
        exact congrArg b (Fin.ext (by simp [finCycPrev]))
      | succ i' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg b (Fin.ext (by simp [finCycPrev]))

/-- **Exact `RootedCactus` expansion of `sepWordNativeVal` for slot-dependent separated kernels.** -/
theorem sepWordNativeVal_eq_sum_cactus_pi {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (us : Fin k → Polynomial ℝ) (P : Fin k → SepKernel) :
    sepWordNativeVal lam (List.ofFn fun i : Fin k => (us i, P i)) =
      ((∑ T : RootedCactus k,
        nativeCactusValEdge hl (nativeBCumulantDensity hl) (fun i => sepPolyEval (P i)) T
          (fun i x => (us i).eval x) : ℝ) : ℂ) := by
  unfold sepWordNativeVal
  have hreal : ((expandSepTerms (List.ofFn fun i : Fin k => (us i, P i))).map fun ch =>
      ((Pinch.state (canonicalHeatQ lam) (polyFieldWord (cycleSepChoice ch)) : ℝ) : ℂ)).sum =
      ((((expandSepTerms (List.ofFn fun i : Fin k => (us i, P i))).map fun ch =>
        Pinch.state (canonicalHeatQ lam) (polyFieldWord (cycleSepChoice ch))).sum : ℝ) : ℂ) := by
    induction (expandSepTerms (List.ofFn fun i : Fin k => (us i, P i))) with
    | nil => simp
    | cons a rest ih => simp [ih]
  rw [hreal]; congr 1
  rw [list_sum_expandSepTerms_pi]
  have hterm : ∀ idx : (∀ i : Fin k, Fin (P i).length),
      Pinch.state (canonicalHeatQ lam)
        (polyFieldWord (cycleSepChoice (List.ofFn fun i : Fin k => (us i * ((P i).get (idx i)).1, ((P i).get (idx i)).2)))) =
      ∑ T : RootedCactus k,
        nativeCactusValEdge hl (nativeBCumulantDensity hl)
          (fun i x y => ((P i).get (idx i)).1.eval x * ((P i).get (idx i)).2.eval y) T
          (fun i x => (us i).eval x) := by
    intro idx
    rw [cycleSepChoice_ofFn, pinch_state_polyFieldWord_eq_sum_cactus hl]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold nativeCactusVal nativeCactusValEdge
    refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    have hfun : (fun i x => (((P (finCycPrev i)).get (idx (finCycPrev i))).2 *
        (us i * ((P i).get (idx i)).1)).eval x) =
        fun i x => ((P (finCycPrev i)).get (idx (finCycPrev i))).2.eval x *
          (us i).eval x * ((P i).get (idx i)).1.eval x := by
      funext i x; simp only [Polynomial.eval_mul]; ring
    rw [hfun]
    exact nativeCactusCondFn_rank1_edge hl (nativeBCumulantDensity hl) T
      (fun i x => (us i).eval x) (fun i x => ((P i).get (idx i)).1.eval x)
      (fun i x => ((P i).get (idx i)).2.eval x) x₀
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact (nativeCactusValEdge_sum_sepKernel hl (nativeBCumulantDensity hl)
    (nativeBCumulantDensity_continuousOn hl) T P (fun i x => (us i).eval x)
    (fun i => (us i).continuous.continuousOn)).symm

/-- Helper: `AEStronglyMeasurable` on `μ.prod μ'` for any function continuous on `I ×ˢ I` composed
with two coordinate projections of `xsMap`. -/
private theorem aesm_continuousOn_pair_xsMap {lam : ℝ} (hl : 0 < lam) {r : ℕ}
    {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (s t : Fin r) :
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let μ' : Measure (Fin (r - 1) → ℝ) := Measure.pi fun _ => μ
    let xsMap : ℝ × (Fin (r - 1) → ℝ) → Fin r → ℝ :=
      fun p u => if hu : u.val = 0 then p.1 else p.2 ⟨u.val - 1, by have := u.isLt; omega⟩
    AEStronglyMeasurable (fun p : ℝ × (Fin (r - 1) → ℝ) => K (xsMap p s) (xsMap p t)) (μ.prod μ') := by
  intro μ μ' xsMap
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let Kpi : Set (Fin (r - 1) → ℝ) := Set.pi Set.univ fun _ => I
  have hcoord : ∀ u : Fin r, Continuous (fun p : ℝ × (Fin (r - 1) → ℝ) => xsMap p u) := fun u => by
    dsimp only [xsMap]; split_ifs
    · exact continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have hpair_c : ContinuousOn (fun p : ℝ × (Fin (r - 1) → ℝ) => K (xsMap p s) (xsMap p t)) (I ×ˢ Kpi) :=
    hK.comp ((hcoord s).continuousOn.prodMk (hcoord t).continuousOn) fun p hp => by
      constructor
      · dsimp only [xsMap]
        split_ifs
        · exact hp.1
        · exact hp.2 _ (Set.mem_univ _)
      · dsimp only [xsMap]
        split_ifs
        · exact hp.1
        · exact hp.2 _ (Set.mem_univ _)
  have hmeas_set : MeasurableSet (I ×ˢ Kpi) :=
    measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hae : ∀ᵐ p ∂(μ.prod μ'), p ∈ I ×ˢ Kpi := by
    have h1 : ∀ᵐ p ∂(μ.prod μ'), p.1 ∈ I := MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
    have h2 : ∀ᵐ p ∂(μ.prod μ'), p.2 ∈ Kpi := MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae (ae_pi_mem_Icc hl (r - 1))
    exact h1.and h2
  have hind : AEStronglyMeasurable (Set.indicator (I ×ˢ Kpi) (fun p => K (xsMap p s) (xsMap p t))) (μ.prod μ') :=
    (aestronglyMeasurable_indicator_iff hmeas_set).mpr (hpair_c.aestronglyMeasurable hmeas_set)
  exact hind.congr (hae.mono fun p hp => Set.indicator_of_mem hp _)

/-- Dominated convergence for `nativeCactusCondFnEdge` under uniformly bounded continuous edge
kernels `Kn → K` on `I ×ˢ I` and uniformly bounded measurable test functions `fn → f` a.e. under `qLaw hl`. -/
theorem nativeCactusCondFnEdge_tendsto_dom {lam : ℝ} (hl : 0 < lam)
    (c : {r : ℕ} → (Fin r → ℝ) → ℝ)
    (hc_cont : ∀ r, ContinuousOn c (Set.pi Set.univ fun _ : Fin r => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ∀ {k : ℕ} (T : RootedCactus k)
      (Kn : ℕ → Fin k → ℝ → ℝ → ℝ) (K : Fin k → ℝ → ℝ → ℝ)
      (fn : ℕ → Fin k → ℝ → ℝ) (f : Fin k → ℝ → ℝ)
      (MK Mf : ℝ), 0 ≤ MK → 0 ≤ Mf →
      (∀ n i, ContinuousOn (fun p : ℝ × ℝ => Kn n i p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      (∀ i, ContinuousOn (fun p : ℝ × ℝ => K i p.1 p.2)
        (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) →
      (∀ n i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |Kn n i x y| ≤ MK) →
      (∀ i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |K i x y| ≤ MK) →
      (∀ i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        ∀ y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
          Tendsto (fun n => Kn n i x y) atTop (𝓝 (K i x y))) →
      (∀ n i, AEStronglyMeasurable (fn n i) (qLaw hl : Measure ℝ)) →
      (∀ i, AEStronglyMeasurable (f i) (qLaw hl : Measure ℝ)) →
      (∀ n i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |fn n i x| ≤ Mf) →
      (∀ i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), |f i x| ≤ Mf) →
      (∀ i, ∀ᵐ x ∂(qLaw hl : Measure ℝ), Tendsto (fun n => fn n i x) atTop (𝓝 (f i x))) →
      ∃ B_T : ℝ, 0 ≤ B_T ∧
        (∀ n, AEStronglyMeasurable (nativeCactusCondFnEdge hl c (Kn n) T (fn n)) (qLaw hl : Measure ℝ)) ∧
        AEStronglyMeasurable (nativeCactusCondFnEdge hl c K T f) (qLaw hl : Measure ℝ) ∧
        (∀ n, ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
          |nativeCactusCondFnEdge hl c (Kn n) T (fn n) x₀| ≤ B_T) ∧
        (∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
          |nativeCactusCondFnEdge hl c K T f x₀| ≤ B_T) ∧
        ∀ᵐ x₀ ∂(qLaw hl : Measure ℝ),
          Tendsto (fun n => nativeCactusCondFnEdge hl c (Kn n) T (fn n) x₀) atTop
            (𝓝 (nativeCactusCondFnEdge hl c K T f x₀)) := by
  intro k T
  induction T with
  | empty =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨1, zero_le_one, fun _ => aestronglyMeasurable_const, aestronglyMeasurable_const,
      fun _ _ _ => by simp [nativeCactusCondFnEdge], fun _ _ => by simp [nativeCactusCondFnEdge],
      Eventually.of_forall fun _ => tendsto_const_nhds⟩
  | @node k' V h0 children ih =>
    intro Kn K fn f MK Mf hMK hMf hKn_c hK_c hKn_bd hK_bd hKn_lim hfn_m hf_m hfn_bd hf_bd hfn_lim
    let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ => μ
    have hprob' : IsProbabilityMeasure μ' := inferInstance
    have hch := fun s : Fin V.card =>
      ih s (fun n => gapSubfun V (Kn n) s) (gapSubfun V K s)
        (fun n => gapSubfun V (fn n) s) (gapSubfun V f s) MK Mf hMK hMf
        (fun n _ => hKn_c n _) (fun _ => hK_c _) (fun n _ => hKn_bd n _) (fun _ => hK_bd _) (fun _ => hKn_lim _)
        (fun n _ => hfn_m n _) (fun _ => hf_m _) (fun n _ => hfn_bd n _) (fun _ => hf_bd _) (fun _ => hfn_lim _)
    choose Bch hBch_nn hBch_nm hBch_m hBch_nbd hBch_bd hBch_lim using hch
    obtain ⟨Mc, hMc⟩ := (isCompact_univ_pi fun _ : Fin V.card =>
      isCompact_Icc (a := -bohrRawRadius lam) (b := bohrRawRadius lam)).exists_bound_of_continuousOn (hc_cont V.card)
    let Mc' : ℝ := max 0 Mc
    have hMc_nn : 0 ≤ Mc' := le_max_left _ _
    have hc_bd : ∀ xs : Fin V.card → ℝ, (∀ s, xs s ∈ I) → |c xs| ≤ Mc' := fun xs hxs =>
      (hMc xs (fun s _ => hxs s)).trans (le_max_right _ _)
    let B_T : ℝ := Mc' * MK ^ V.card * ∏ s : Fin V.card, (Mf * Bch (finCycPrev s))
    have hB_T_nn : 0 ≤ B_T := mul_nonneg (mul_nonneg hMc_nn (pow_nonneg hMK _))
      (Finset.prod_nonneg fun s _ => mul_nonneg hMf (hBch_nn _))
    let xsMap (p : ℝ × (Fin (V.card - 1) → ℝ)) (s : Fin V.card) : ℝ :=
      if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by have := s.isLt; omega⟩
    have hxs_mp : ∀ s : Fin V.card, MeasurePreserving (fun p => xsMap p s) (μ.prod μ') μ := fun s => by
      dsimp only [xsMap]; split_ifs
      · exact MeasureTheory.measurePreserving_fst
      · exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) _).comp
          MeasureTheory.measurePreserving_snd
    have hc_aesm : AEStronglyMeasurable (fun p : ℝ × (Fin (V.card - 1) → ℝ) => c (xsMap p)) (μ.prod μ') := by
      let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
      have hcoord : ∀ u : Fin V.card, Continuous (fun p : ℝ × (Fin (V.card - 1) → ℝ) => xsMap p u) := fun u => by
        dsimp only [xsMap]; split_ifs
        · exact continuous_fst
        · exact (continuous_apply _).comp continuous_snd
      have hc_on : ContinuousOn (fun p : ℝ × (Fin (V.card - 1) → ℝ) => c (xsMap p)) (I ×ˢ Kpi) :=
        (hc_cont V.card).comp (continuous_pi hcoord).continuousOn fun p hp u _ => by
          dsimp only [xsMap]
          split_ifs
          · exact hp.1
          · exact hp.2 _ (Set.mem_univ _)
      have hmeas_set : MeasurableSet (I ×ˢ Kpi) :=
        measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      have hae : ∀ᵐ p ∂(μ.prod μ'), p ∈ I ×ˢ Kpi :=
        (MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)).and
          (MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae (ae_pi_mem_Icc hl (V.card - 1)))
      exact ((aestronglyMeasurable_indicator_iff hmeas_set).mpr
        (hc_on.aestronglyMeasurable hmeas_set)).congr (hae.mono fun p hp => Set.indicator_of_mem hp _)
    let F_node (K' : Fin (k' + 1) → ℝ → ℝ → ℝ) (f' : Fin (k' + 1) → ℝ → ℝ)
        (p : ℝ × (Fin (V.card - 1) → ℝ)) : ℝ :=
      c (xsMap p) *
        (∏ s : Fin V.card, K' (outerIdx V s) (xsMap p s) (xsMap p (finCycNext s))) *
        ∏ s : Fin V.card,
          f' (outerIdx V s) (xsMap p s) *
            nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s)) (xsMap p s)
    have hF_aesm : ∀ (K' : Fin (k' + 1) → ℝ → ℝ → ℝ) (f' : Fin (k' + 1) → ℝ → ℝ),
        (∀ i, ContinuousOn (fun q : ℝ × ℝ => K' i q.1 q.2) (I ×ˢ I)) →
        (∀ i, AEStronglyMeasurable (f' i) μ) →
        (∀ s : Fin V.card, AEStronglyMeasurable (nativeCactusCondFnEdge hl c
          (gapSubfun V K' s) (children s) (gapSubfun V f' s)) μ) →
        AEStronglyMeasurable (F_node K' f') (μ.prod μ') := by
      intro K' f' hK' hf' hch'
      have h1 : AEStronglyMeasurable (fun p => ∏ s : Fin V.card, K' (outerIdx V s) (xsMap p s) (xsMap p (finCycNext s))) (μ.prod μ') :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ =>
          aesm_continuousOn_pair_xsMap hl (hK' (outerIdx V s)) s (finCycNext s)
      have h2 : AEStronglyMeasurable (fun p => ∏ s : Fin V.card,
          f' (outerIdx V s) (xsMap p s) *
            nativeCactusCondFnEdge hl c (gapSubfun V K' (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s)) (xsMap p s)) (μ.prod μ') :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ =>
          ((hf' (outerIdx V s)).comp_measurePreserving (hxs_mp s)).mul
            ((hch' (finCycPrev s)).comp_measurePreserving (hxs_mp s))
      exact (hc_aesm.mul h1).mul h2
    have hFn_aesm : ∀ n, AEStronglyMeasurable (F_node (Kn n) (fn n)) (μ.prod μ') := fun n =>
      hF_aesm (Kn n) (fn n) (hKn_c n) (hfn_m n) (fun s => hBch_nm s n)
    have hF_lim_aesm : AEStronglyMeasurable (F_node K f) (μ.prod μ') :=
      hF_aesm K f hK_c hf_m hBch_m
    have hFn_bd : ∀ n x₀, x₀ ∈ I → ∀ᵐ ys ∂μ', ‖F_node (Kn n) (fn n) (x₀, ys)‖ ≤ B_T := by
      intro n x₀ hx₀
      filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
      have hxs_I : ∀ s : Fin V.card, xsMap (x₀, ys) s ∈ I := fun s => by
        dsimp only [xsMap]
        split_ifs
        · exact hx₀
        · exact hys _ (Set.mem_univ _)
      dsimp only [F_node]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 := hc_bd (xsMap (x₀, ys)) hxs_I
      have h2 : (∏ s : Fin V.card, |Kn n (outerIdx V s) (xsMap (x₀, ys) s) (xsMap (x₀, ys) (finCycNext s))|) ≤ MK ^ V.card := by
        calc _ ≤ ∏ _s : Fin V.card, MK :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => hKn_bd n _ _ (hxs_I s) _ (hxs_I _)
          _ = MK ^ V.card := by simp
      have h3 : (∏ s : Fin V.card, |fn n (outerIdx V s) (xsMap (x₀, ys) s) *
            nativeCactusCondFnEdge hl c (gapSubfun V (Kn n) (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V (fn n) (finCycPrev s)) (xsMap (x₀, ys) s)|) ≤
          ∏ s : Fin V.card, (Mf * Bch (finCycPrev s)) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hfn_bd n _ _ (hxs_I s)) (hBch_nbd (finCycPrev s) n _ (hxs_I s)) (abs_nonneg _) hMf
      exact mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn)
        h3 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hMc_nn (pow_nonneg hMK _))
    have hF_bd : ∀ x₀, x₀ ∈ I → ∀ᵐ ys ∂μ', ‖F_node K f (x₀, ys)‖ ≤ B_T := by
      intro x₀ hx₀
      filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
      have hxs_I : ∀ s : Fin V.card, xsMap (x₀, ys) s ∈ I := fun s => by
        dsimp only [xsMap]
        split_ifs
        · exact hx₀
        · exact hys _ (Set.mem_univ _)
      dsimp only [F_node]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 := hc_bd (xsMap (x₀, ys)) hxs_I
      have h2 : (∏ s : Fin V.card, |K (outerIdx V s) (xsMap (x₀, ys) s) (xsMap (x₀, ys) (finCycNext s))|) ≤ MK ^ V.card := by
        calc _ ≤ ∏ _s : Fin V.card, MK :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => hK_bd _ _ (hxs_I s) _ (hxs_I _)
          _ = MK ^ V.card := by simp
      have h3 : (∏ s : Fin V.card, |f (outerIdx V s) (xsMap (x₀, ys) s) *
            nativeCactusCondFnEdge hl c (gapSubfun V K (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V f (finCycPrev s)) (xsMap (x₀, ys) s)|) ≤
          ∏ s : Fin V.card, (Mf * Bch (finCycPrev s)) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hf_bd _ _ (hxs_I s)) (hBch_bd (finCycPrev s) _ (hxs_I s)) (abs_nonneg _) hMf
      exact mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn)
        h3 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hMc_nn (pow_nonneg hMK _))
    -- Pointwise convergence on `(μ.prod μ')`-a.e. `(x₀, ys)`!
    have hprod_lim : ∀ᵐ p ∂(μ.prod μ'),
        Tendsto (fun n => F_node (Kn n) (fn n) p) atTop (𝓝 (F_node K f p)) := by
      have hae_I : ∀ᵐ p ∂(μ.prod μ'), ∀ s : Fin V.card, xsMap p s ∈ I :=
        ae_all_iff.mpr fun s => (hxs_mp s).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
      have hae_fn : ∀ᵐ p ∂(μ.prod μ'), ∀ s : Fin V.card,
          Tendsto (fun n => fn n (outerIdx V s) (xsMap p s)) atTop (𝓝 (f (outerIdx V s) (xsMap p s))) :=
        ae_all_iff.mpr fun s => (hxs_mp s).quasiMeasurePreserving.ae (hfn_lim (outerIdx V s))
      have hae_ch : ∀ᵐ p ∂(μ.prod μ'), ∀ s : Fin V.card,
          Tendsto (fun n => nativeCactusCondFnEdge hl c (gapSubfun V (Kn n) (finCycPrev s))
            (children (finCycPrev s)) (gapSubfun V (fn n) (finCycPrev s)) (xsMap p s)) atTop
            (𝓝 (nativeCactusCondFnEdge hl c (gapSubfun V K (finCycPrev s))
              (children (finCycPrev s)) (gapSubfun V f (finCycPrev s)) (xsMap p s))) :=
        ae_all_iff.mpr fun s => (hxs_mp s).quasiMeasurePreserving.ae (hBch_lim (finCycPrev s))
      filter_upwards [hae_I, hae_fn, hae_ch] with p hpI hpf hpch
      refine (tendsto_const_nhds.mul (tendsto_finset_prod Finset.univ fun s _ =>
        hKn_lim (outerIdx V s) _ (hpI s) _ (hpI (finCycNext s)))).mul
        (tendsto_finset_prod Finset.univ fun s _ => (hpf s).mul (hpch s))
    -- Slice `hprod_lim` and `hFn_aesm` via Fubini (`Measure.ae_ae_of_ae_prod` & `AEStronglyMeasurable.prodMk_left` / `integral_prod_right'`)
    refine ⟨B_T, hB_T_nn,
      fun n => (hFn_aesm n).integral_prod_right',
      hF_lim_aesm.integral_prod_right',
      fun n x₀ hx₀ => by
        simpa [Real.norm_eq_abs, nativeCactusCondFnEdge, F_node] using
          MeasureTheory.norm_integral_le_of_norm_le_const (hFn_bd n x₀ hx₀),
      fun x₀ hx₀ => by
        simpa [Real.norm_eq_abs, nativeCactusCondFnEdge, F_node] using
          MeasureTheory.norm_integral_le_of_norm_le_const (hF_bd x₀ hx₀),
      ?_⟩
    have hae_slice_lim : ∀ᵐ x₀ ∂μ, ∀ᵐ ys ∂μ',
        Tendsto (fun n => F_node (Kn n) (fn n) (x₀, ys)) atTop (𝓝 (F_node K f (x₀, ys))) :=
      Measure.ae_ae_of_ae_prod hprod_lim
    have hae_slice_m : ∀ᵐ x₀ ∂μ, ∀ n, AEStronglyMeasurable (fun ys => F_node (Kn n) (fn n) (x₀, ys)) μ' :=
      ae_all_iff.mpr fun n => (hFn_aesm n).prodMk_left
    filter_upwards [qLaw_ae_mem_Icc hl, hae_slice_lim, hae_slice_m] with x₀ hx₀ hlim hm
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_T)
      hm (integrable_const B_T) (fun n => hFn_bd n x₀ hx₀) hlim

/-- Simultaneous one-factor-at-a-time approximation returning BOTH the uniform matrix trace bound
AND the slot-by-slot sup-norm bounds on `us : Fin k → Polynomial ℝ` and `P : Fin k → SepKernel`. -/
private theorem exists_sep_approx_for_word_explicit {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (fs : Fin k → SingleTest lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ (us : Fin k → Polynomial ℝ) (P : Fin k → SepKernel),
      (∀ i : Fin k, ‖fs i - Pinch.probe lam (us i)‖ < ε) ∧
      (∀ i : Fin k, ‖recKernelTest hl - sepKernelTest lam (P i)‖ < ε) ∧
      ∀ {D : ℕ} (R : Reference D),
        ‖cavg (fieldWord hl R (recRef lam R) (List.ofFn fs)) -
          cavg (sepFieldWord hl R (List.ofFn fun i : Fin k => (us i, P i)))‖ < ε := by
  have hdiag (D : ℕ) (R : Reference D) (f : SingleTest lam) :
      ‖Matrix.diagonal (fun i : Fin D => (f (Sslot hl R i) : ℂ))‖ ≤ ‖f‖ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro i; rw [Complex.norm_real]; exact f.norm_coe_le_norm _
  have hQ_pos : 0 < recRefCeiling lam := recRefCeiling_pos hl
  have hoff_pos : 0 < offPrice lam := by
    unfold offPrice nativeB
    have hq4 : canonicalHeatQ lam ^ 4 < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)) (by norm_num)
    have hsub : 0 < 1 - canonicalHeatQ lam ^ 4 := sub_pos.mpr hq4
    positivity
  have haux : ∀ (m : ℕ) (rem : Fin m → SingleTest lam) (pref : List (Polynomial ℝ × SepKernel))
      (bL : ℝ), 1 ≤ bL →
      (∀ {D : ℕ} (R : Reference D), ‖sepFieldWord hl R pref‖ ≤ bL) →
      ∀ δ > 0, ∃ (us : Fin m → Polynomial ℝ) (P : Fin m → SepKernel),
        (∀ i : Fin m, ‖rem i - Pinch.probe lam (us i)‖ < δ) ∧
        (∀ i : Fin m, ‖recKernelTest hl - sepKernelTest lam (P i)‖ < δ) ∧
        ∀ {D : ℕ} (R : Reference D),
          ‖cavg (sepFieldWord hl R pref * fieldWord hl R (recRef lam R) (List.ofFn rem)) -
           cavg (sepFieldWord hl R (pref ++ List.ofFn fun i : Fin m => (us i, P i)))‖ < δ := by
    intro m
    induction m with
    | zero =>
      intro rem pref bL _ _ δ hδ
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun R => by simp [fieldWord, hδ]⟩
    | succ r ihr =>
      intro rem pref bL hbL hpref δ hδ
      let f : SingleTest lam := rem 0
      let rest : Fin r → SingleTest lam := fun i => rem i.succ
      let bR : ℝ := ((List.ofFn rest).map fun g => (‖g‖ + 1) * recRefCeiling lam).prod
      have hbR_pos : 0 < bR := by
        dsimp [bR]
        clear ihr hpref hbL
        induction (List.ofFn rest) with
        | nil => simp
        | cons g gs ihg =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_pos (mul_pos (by linarith [norm_nonneg g]) hQ_pos) ihg
      have hrest_norm : ∀ {D : ℕ} (R : Reference D),
          ‖fieldWord hl R (recRef lam R) (List.ofFn rest)‖ ≤ bR := by
        intro D R; dsimp [bR]; clear ihr hpref hbL hbR_pos
        induction (List.ofFn rest) with
        | nil =>
          simp only [fieldWord, List.map_nil, List.prod_nil]
          exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)
        | cons g gs ihg =>
          simp only [fieldWord, List.map_cons, List.prod_cons]
          have h1 : ‖Matrix.diagonal (fun i => (g (Sslot hl R i) : ℂ)) * recRef lam R‖ ≤
              (‖g‖ + 1) * recRefCeiling lam :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul ((hdiag D R g).trans (by linarith)) (recRef_opNorm_le hl R)
                (norm_nonneg _) (by linarith [norm_nonneg g]))
          exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 ihg (norm_nonneg _) (by positivity))
      let η₁ : ℝ := min δ (δ / (4 * bL * bR * recRefCeiling lam))
      have hη₁ : 0 < η₁ := lt_min hδ (by positivity)
      obtain ⟨u, hu⟩ := Pinch.approx f hη₁
      let η₂ : ℝ := min δ (δ / (4 * bL * bR * (‖Pinch.probe lam u‖ + 1) * offPrice lam))
      have hη₂ : 0 < η₂ := lt_min hδ (by positivity)
      obtain ⟨P₀, hP₀⟩ := exists_sepKernel_approx (recKernelTest hl) hη₂
      let bL' : ℝ := max 1 (bL * (‖Pinch.probe lam u‖ * sepSchurCeiling lam P₀))
      have hbL' : 1 ≤ bL' := le_max_left _ _
      have hpref' : ∀ {D : ℕ} (R : Reference D), ‖sepFieldWord hl R (pref ++ [(u, P₀)])‖ ≤ bL' := by
        intro D R
        have hsplit : sepFieldWord hl R (pref ++ [(u, P₀)]) =
            sepFieldWord hl R pref *
              (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * sepSchur hl R P₀) := by
          simp [sepFieldWord]
        rw [hsplit]
        have hstep : ‖Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * sepSchur hl R P₀‖ ≤
            ‖Pinch.probe lam u‖ * sepSchurCeiling lam P₀ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul (hdiag D R (Pinch.probe lam u)) (sepSchur_opNorm_le hl R P₀)
              (norm_nonneg _) (norm_nonneg _))
        exact ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hpref R) hstep (norm_nonneg _) (by linarith))).trans (le_max_right _ _)
      obtain ⟨us_r, P_r, hus_r, hP_r, hsuf⟩ := ihr rest (pref ++ [(u, P₀)]) bL' hbL' hpref' (δ / 2) (half_pos hδ)
      refine ⟨Fin.cons u us_r, Fin.cons P₀ P_r, ?_, ?_, fun {D} R => ?_⟩
      · intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact hu.trans_le (min_le_left _ _)
        · exact (hus_r j).trans (half_lt_self hδ)
      · intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact hP₀.trans_le (min_le_left _ _)
        · exact (hP_r j).trans (half_lt_self hδ)
      · have hcat : pref ++ List.ofFn (fun i : Fin (r + 1) => (Fin.cons u us_r i, Fin.cons P₀ P_r i)) =
            (pref ++ [(u, P₀)]) ++ List.ofFn (fun i : Fin r => (us_r i, P_r i)) := by
          rw [List.ofFn_succ]; simp
        rw [hcat]
        let X₁ := sepFieldWord hl R pref * fieldWord hl R (recRef lam R) (List.ofFn rem)
        let X₂ := sepFieldWord hl R (pref ++ [(u, P₀)]) * fieldWord hl R (recRef lam R) (List.ofFn rest)
        let X₃ := sepFieldWord hl R ((pref ++ [(u, P₀)]) ++ List.ofFn fun i : Fin r => (us_r i, P_r i))
        have hE1 : ‖cavg (sepFieldWord hl R pref *
              (Matrix.diagonal (fun i => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ)) * recRef lam R) *
              fieldWord hl R (recRef lam R) (List.ofFn rest))‖ < δ / 4 := by
          have hdisc := cDiscrepancy_opNorm (sepFieldWord hl R pref)
            (Matrix.diagonal (fun i => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ)) * recRef lam R)
            (fieldWord hl R (recRef lam R) (List.ofFn rest))
            (hpref R) (hrest_norm R) (by linarith) hbR_pos.le
          have hu' : ‖f - Pinch.probe lam u‖ < δ / (4 * bL * bR * recRefCeiling lam) :=
            hu.trans_le (min_le_right _ _)
          have hhs' : squaredHS (Matrix.diagonal (fun i => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ)) *
              recRef lam R) ≤ (‖f - Pinch.probe lam u‖ * recRefCeiling lam) ^ 2 := by
            have hdn : ‖Matrix.diagonal (fun i : Fin D => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ))‖ ≤
                ‖f - Pinch.probe lam u‖ := by
              rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
              intro i; rw [← Complex.ofReal_sub, Complex.norm_real]
              exact (f - Pinch.probe lam u).norm_coe_le_norm _
            calc squaredHS _
                ≤ ‖Matrix.diagonal (fun i => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ))‖ ^ 2 *
                    squaredHS (recRef lam R) := Quenched.cost_prod _ _
              _ ≤ ‖f - Pinch.probe lam u‖ ^ 2 * recRefCeiling lam ^ 2 :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdn 2)
                    ((squaredHS_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) (recRef_opNorm_le hl R) 2))
                    (Quenched.cost_nn _) (sq_nonneg _)
              _ = (‖f - Pinch.probe lam u‖ * recRefCeiling lam) ^ 2 := by ring
          have hsq' : Real.sqrt (squaredHS _) ≤ ‖f - Pinch.probe lam u‖ * recRefCeiling lam :=
            (Real.sqrt_le_sqrt hhs').trans_eq (Real.sqrt_sq (mul_nonneg (norm_nonneg _) hQ_pos.le))
          calc ‖cavg _‖
              ≤ bL * bR * Real.sqrt (squaredHS _) := hdisc
            _ ≤ bL * bR * (‖f - Pinch.probe lam u‖ * recRefCeiling lam) :=
                mul_le_mul_of_nonneg_left hsq' (by positivity)
            _ < bL * bR * ((δ / (4 * bL * bR * recRefCeiling lam)) * recRefCeiling lam) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu' hQ_pos) (by positivity)
            _ = δ / 4 := by field_simp [hbR_pos.ne', hQ_pos.ne', (show bL ≠ 0 by linarith)]
        have hE2 : ‖cavg (sepFieldWord hl R pref *
              (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * (recRef lam R - sepSchur hl R P₀)) *
              fieldWord hl R (recRef lam R) (List.ofFn rest))‖ < δ / 4 := by
          have hdisc := cDiscrepancy_opNorm (sepFieldWord hl R pref)
            (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * (recRef lam R - sepSchur hl R P₀))
            (fieldWord hl R (recRef lam R) (List.ofFn rest))
            (hpref R) (hrest_norm R) (by linarith) hbR_pos.le
          have hP' : ‖recKernelTest hl - sepKernelTest lam P₀‖ <
              δ / (4 * bL * bR * (‖Pinch.probe lam u‖ + 1) * offPrice lam) :=
            hP₀.trans_le (min_le_right _ _)
          have hhs : squaredHS (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) *
              (recRef lam R - sepSchur hl R P₀)) ≤
              ((‖Pinch.probe lam u‖ + 1) * ‖recKernelTest hl - sepKernelTest lam P₀‖ * offPrice lam) ^ 2 := by
            have h1 := Quenched.cost_prod (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)))
              (recRef lam R - sepSchur hl R P₀)
            have h2 : ‖Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ))‖ ^ 2 ≤
                (‖Pinch.probe lam u‖ + 1) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((hdiag D R (Pinch.probe lam u)).trans (by linarith)) 2
            calc squaredHS _
                ≤ (‖Pinch.probe lam u‖ + 1) ^ 2 *
                    (‖recKernelTest hl - sepKernelTest lam P₀‖ ^ 2 * offPrice lam ^ 2) :=
                  h1.trans (mul_le_mul h2 (squaredHS_recRef_sub_sepSchur_le hl R P₀) (Quenched.cost_nn _) (sq_nonneg _))
              _ = ((‖Pinch.probe lam u‖ + 1) * ‖recKernelTest hl - sepKernelTest lam P₀‖ * offPrice lam) ^ 2 := by ring
          have hsq : Real.sqrt (squaredHS _) ≤
              (‖Pinch.probe lam u‖ + 1) * ‖recKernelTest hl - sepKernelTest lam P₀‖ * offPrice lam :=
            (Real.sqrt_le_sqrt hhs).trans_eq (Real.sqrt_sq (by positivity))
          have hstrict : (‖Pinch.probe lam u‖ + 1) * ‖recKernelTest hl - sepKernelTest lam P₀‖ * offPrice lam <
              (‖Pinch.probe lam u‖ + 1) * (δ / (4 * bL * bR * (‖Pinch.probe lam u‖ + 1) * offPrice lam)) * offPrice lam :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hP' (by linarith [norm_nonneg (Pinch.probe lam u)])) hoff_pos
          calc ‖cavg _‖
              ≤ bL * bR * Real.sqrt (squaredHS _) := hdisc
            _ ≤ bL * bR * ((‖Pinch.probe lam u‖ + 1) * ‖recKernelTest hl - sepKernelTest lam P₀‖ * offPrice lam) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ < bL * bR * _ := mul_lt_mul_of_pos_left hstrict (by positivity)
            _ = δ / 4 := by
                have hu1 : ‖Pinch.probe lam u‖ + 1 ≠ 0 := by linarith [norm_nonneg (Pinch.probe lam u)]
                field_simp [hbR_pos.ne', hoff_pos.ne', hu1, (show bL ≠ 0 by linarith)]
        have hhead : ‖cavg X₁ - cavg X₂‖ < δ / 2 := by
          have hsum_eq : X₁ - X₂ =
              sepFieldWord hl R pref *
                (Matrix.diagonal (fun i => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ)) * recRef lam R) *
                fieldWord hl R (recRef lam R) (List.ofFn rest) +
              sepFieldWord hl R pref *
                (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * (recRef lam R - sepSchur hl R P₀)) *
                fieldWord hl R (recRef lam R) (List.ofFn rest) := by
            have hpref_split : sepFieldWord hl R (pref ++ [(u, P₀)]) =
                sepFieldWord hl R pref *
                  (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * sepSchur hl R P₀) := by
              simp [sepFieldWord]
            have hdiag_sub : Matrix.diagonal (fun i : Fin D => ((f (Sslot hl R i) - Pinch.probe lam u (Sslot hl R i)) : ℂ)) =
                Matrix.diagonal (fun i => (f (Sslot hl R i) : ℂ)) -
                Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) := by
              ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
            dsimp [X₁, X₂]; rw [hpref_split, List.ofFn_succ]
            simp only [fieldWord, List.map_cons, List.prod_cons, hdiag_sub,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            change sepFieldWord hl R pref * (Matrix.diagonal (fun i => (f (Sslot hl R i) : ℂ)) * (recRef lam R * _)) -
              sepFieldWord hl R pref * (Matrix.diagonal (fun i => (Pinch.probe lam u (Sslot hl R i) : ℂ)) * (sepSchur hl R P₀ * _)) = _
            abel
          rw [← cavg_sub, hsum_eq, cavg_add]
          exact (norm_add_le _ _).trans_lt (by linarith)
        have htri := norm_sub_le_norm_sub_add_norm_sub (cavg X₁) (cavg X₂) (cavg X₃)
        have hsuf' := hsuf R
        linarith
  obtain ⟨us, P, hus, hP, hR⟩ := haux k fs [] 1 le_rfl (fun {D} R => by
    simp only [sepFieldWord, List.map_nil, List.prod_nil]
    exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)) ε hε
  refine ⟨us, P, hus, hP, fun R => ?_⟩
  simpa [sepFieldWord] using hR R

/-- **Exact `RootedCactus` expansion of `nativeContinuousWordMean` for EVERY continuous word `fs`:**
`nativeContinuousWordMean hl (List.ofFn fs) = ∑ T : RootedCactus k, nativeCactusVal hl (nativeQCumulantDensity hl) T (singleTestExt hl ∘ fs)`. -/
theorem nativeContinuousWordMean_eq_sum_cactus {lam : ℝ} (hl : 0 < lam) {k : ℕ}
    (fs : Fin k → SingleTest lam) :
    nativeContinuousWordMean hl (List.ofFn fs) =
      ((∑ T : RootedCactus k,
        nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => singleTestExt hl (fs i) x) : ℝ) : ℂ) := by
  let H₀ := (cOriginal hl).cfrozen
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hex : ∀ n : ℕ, ∃ p : (Fin k → Polynomial ℝ) × (Fin k → SepKernel),
      (∀ i : Fin k, ‖fs i - Pinch.probe lam (p.1 i)‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ i : Fin k, ‖recKernelTest hl - sepKernelTest lam (p.2 i)‖ < 1 / ((n : ℝ) + 1)) ∧
      ∀ {D : ℕ} (R : Reference D),
        ‖cavg (fieldWord hl R (recRef lam R) (List.ofFn fs)) -
          cavg (sepFieldWord hl R (List.ofFn fun i : Fin k => (p.1 i, p.2 i)))‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨us, P, hus, hP, hR⟩ := exists_sep_approx_for_word_explicit hl fs (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨(us, P), hus, hP, hR⟩
  choose seq hseq_u hseq_P hseq_R using hex
  let usSeq (n : ℕ) := (seq n).1
  let PSeq (n : ℕ) := (seq n).2
  -- Limit 1: `sepWordNativeVal lam (List.ofFn (usSeq n, PSeq n)) → nativeContinuousWordMean hl (List.ofFn fs)`
  have hlim1 : Tendsto (fun n : ℕ => sepWordNativeVal lam (List.ofFn fun i : Fin k => (usSeq n i, PSeq n i)))
      atTop (𝓝 (nativeContinuousWordMean hl (List.ofFn fs))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
    filter_upwards [hinv] with n hn
    rw [dist_eq_norm]
    have hdiff := (cavg_sepFieldWord_limit hl H₀ (List.ofFn fun i : Fin k => (usSeq n i, PSeq n i))).sub
      (cavg_recRef_continuous_limit hl H₀ (List.ofFn fs))
    have hle : ‖sepWordNativeVal lam (List.ofFn fun i : Fin k => (usSeq n i, PSeq n i)) -
        nativeContinuousWordMean hl (List.ofFn fs)‖ ≤ 1 / ((n : ℝ) + 1) := by
      refine le_of_tendsto hdiff.norm (Eventually.of_forall fun j => ?_)
      rw [norm_sub_rev]
      exact (hseq_R n (slot H₀.toFrozen j)).le
    exact hle.trans_lt hn
  -- Limit 2: `sepWordNativeVal` equals the `RootedCactus` sum, which converges by dominated convergence to RHS!
  have hlim2 : Tendsto (fun n : ℕ => sepWordNativeVal lam (List.ofFn fun i : Fin k => (usSeq n i, PSeq n i)))
      atTop (𝓝 (((∑ T : RootedCactus k,
        nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => singleTestExt hl (fs i) x) : ℝ) : ℂ))) := by
    simp_rw [sepWordNativeVal_eq_sum_cactus_pi hl]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine tendsto_finset_sum Finset.univ fun T _ => ?_
    let MK : ℝ := ‖recKernelTest hl‖ + 1
    let Mf : ℝ := (∑ i : Fin k, ‖fs i‖) + 1
    have hMK : 0 ≤ MK := by dsimp [MK]; linarith [norm_nonneg (recKernelTest hl)]
    have hMf : 0 ≤ Mf := by dsimp [Mf]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (fs i)]
    have hH_cont : ContinuousOn (fun p : ℝ × ℝ => nativeHkerKernel lam p.1 p.2) (I ×ˢ I) := by
      have h1 : Continuous (fun p : Cell lam × Cell lam => recKernelTest hl p) := (recKernelTest hl).continuous
      have h2 : Continuous (fun p : ℝ × ℝ => recKernelTest hl (SourceLimit.point hl p.1, SourceLimit.point hl p.2)) :=
        h1.comp (continuous_projIcc.prodMap continuous_projIcc)
      refine h2.continuousOn.congr fun p hp => ?_
      simp [recKernelTest, recKernel, nativeHkerKernel, SourceLimit.point,
        Set.projIcc_of_mem _ hp.1, Set.projIcc_of_mem _ hp.2]
    have hK_bd : ∀ (x : ℝ), x ∈ I → ∀ (y : ℝ), y ∈ I → |nativeHkerKernel lam x y| ≤ MK := fun x hx y hy => by
      have heq : nativeHkerKernel lam x y = recKernelTest hl (SourceLimit.point hl x, SourceLimit.point hl y) := by
        simp [recKernelTest, recKernel, nativeHkerKernel, SourceLimit.point,
          Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]
      rw [heq]; exact ((recKernelTest hl).norm_coe_le_norm _).trans (by dsimp [MK]; linarith)
    have hKn_bd : ∀ n i, ∀ x ∈ I, ∀ y ∈ I, |sepPolyEval (PSeq n i) x y| ≤ MK := fun n i x hx y hy => by
      rw [sepPolyEval_eq_sepKernelTest hl (PSeq n i) hx hy]
      have h1 := (recKernelTest hl - sepKernelTest lam (PSeq n i)).norm_coe_le_norm
        (SourceLimit.point hl x, SourceLimit.point hl y)
      have h2 := (hseq_P n i).le.trans (show 1 / ((n : ℝ) + 1) ≤ 1 by rw [div_le_one (by positivity)]; linarith)
      have h3 := (recKernelTest hl).norm_coe_le_norm (SourceLimit.point hl x, SourceLimit.point hl y)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1 h3
      have htri := abs_sub_abs_le_abs_sub
        (sepKernelTest lam (PSeq n i) (SourceLimit.point hl x, SourceLimit.point hl y))
        (recKernelTest hl (SourceLimit.point hl x, SourceLimit.point hl y))
      dsimp [MK]; linarith [abs_sub_comm (recKernelTest hl (SourceLimit.point hl x, SourceLimit.point hl y))
        (sepKernelTest lam (PSeq n i) (SourceLimit.point hl x, SourceLimit.point hl y))]
    have hKn_lim : ∀ i, ∀ x ∈ I, ∀ y ∈ I,
        Tendsto (fun n => sepPolyEval (PSeq n i) x y) atTop (𝓝 (nativeHkerKernel lam x y)) := by
      intro i x hx y hy
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn
      rw [Real.dist_eq, sepPolyEval_eq_sepKernelTest hl (PSeq n i) hx hy]
      have heq : nativeHkerKernel lam x y = recKernelTest hl (SourceLimit.point hl x, SourceLimit.point hl y) := by
        simp [recKernelTest, recKernel, nativeHkerKernel, SourceLimit.point,
          Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]
      rw [heq, abs_sub_comm]
      have h1 := (recKernelTest hl - sepKernelTest lam (PSeq n i)).norm_coe_le_norm
        (SourceLimit.point hl x, SourceLimit.point hl y)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt ((hseq_P n i).trans hn)
    have hf_bd : ∀ i, ∀ x ∈ I, |singleTestExt hl (fs i) x| ≤ Mf := fun i x _ => by
      exact (singleTestExt_abs_le hl (fs i) x).trans
        (by dsimp [Mf]; linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (fs j)) (Finset.mem_univ i)])
    have hfn_bd : ∀ n i, ∀ x ∈ I, |(usSeq n i).eval x| ≤ Mf := fun n i x hx => by
      rw [← singleTestExt_probe_eq_eval hl (usSeq n i) hx]
      have h1 := (fs i - Pinch.probe lam (usSeq n i)).norm_coe_le_norm (SourceLimit.point hl x)
      have h2 := (hseq_u n i).le.trans (show 1 / ((n : ℝ) + 1) ≤ 1 by rw [div_le_one (by positivity)]; linarith)
      have h3 := (fs i).norm_coe_le_norm (SourceLimit.point hl x)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1 h3
      have h4 : ‖fs i‖ ≤ ∑ j : Fin k, ‖fs j‖ :=
        Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (fs j)) (Finset.mem_univ i)
      dsimp [singleTestExt, Mf]
      linarith [abs_sub_abs_le_abs_sub (Pinch.probe lam (usSeq n i) (SourceLimit.point hl x))
        (fs i (SourceLimit.point hl x)),
        abs_sub_comm (fs i (SourceLimit.point hl x)) (Pinch.probe lam (usSeq n i) (SourceLimit.point hl x))]
    have hfn_lim : ∀ i, ∀ᵐ x ∂(qLaw hl : Measure ℝ),
        Tendsto (fun n => (usSeq n i).eval x) atTop (𝓝 (singleTestExt hl (fs i) x)) := by
      intro i
      filter_upwards [qLaw_ae_mem_Icc hl] with x hx
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn
      rw [Real.dist_eq, ← singleTestExt_probe_eq_eval hl (usSeq n i) hx, abs_sub_comm]
      have h1 := (fs i - Pinch.probe lam (usSeq n i)).norm_coe_le_norm (SourceLimit.point hl x)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt ((hseq_u n i).trans hn)
    obtain ⟨B_T, _, hnm, _, hnbd, _, hlim_ae⟩ :=
      nativeCactusCondFnEdge_tendsto_dom hl (nativeBCumulantDensity hl) (nativeBCumulantDensity_continuousOn hl)
        T (fun n i => sepPolyEval (PSeq n i)) (fun _ => nativeHkerKernel lam)
        (fun n i x => (usSeq n i).eval x) (fun i x => singleTestExt hl (fs i) x) MK Mf hMK hMf
        (fun n i => (sepPolyEval_continuous (PSeq n i)).continuousOn) (fun _ => hH_cont)
        hKn_bd (fun _ => hK_bd) hKn_lim
        (fun n i => (usSeq n i).continuous.aestronglyMeasurable)
        (fun i => (singleTestExt_continuous hl (fs i)).aestronglyMeasurable)
        hfn_bd hf_bd hfn_lim
    rw [← nativeCactusVal_edgeMul_nativeQ hl T, ← nativeCactusValEdge_const hl (nativeBCumulantDensity hl) (nativeHkerKernel lam) T]
    unfold nativeCactusValEdge
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_T) hnm (integrable_const B_T)
      (fun n => (qLaw_ae_mem_Icc hl).mono fun x₀ hx₀ => by rw [Real.norm_eq_abs]; exact hnbd n x₀ hx₀) hlim_ae
  exact tendsto_nhds_unique hlim1 hlim2

end NativeEdgeDistribution

/-! ### Section 2: Coarse Cell Indicator Cactus Representation (`nativeCoarseMoment_eq_sum_cactus`) -/

section CoarseIndicatorCactus

/-- Half-open coarse quantile cell `(q_α, q_{α+1}]`. -/
def coarseCellSet {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) : Set ℝ :=
  Set.Ioc (coarseEndpoint hl hJ₀ α.val α.isLt.le) (coarseEndpoint hl hJ₀ (α.val + 1) α.isLt)

/-- Indicator `1_{(q_α, q_{α+1}]}` of coarse quantile cell `α`. -/
def coarseCellInd {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (x : ℝ) : ℝ :=
  Set.indicator (coarseCellSet hl hJ₀ α) (fun _ => (1 : ℝ)) x

theorem coarseCellInd_measurable {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    Measurable (coarseCellInd hl hJ₀ α) :=
  measurable_const.indicator measurableSet_Ioc

theorem coarseCellInd_bounds {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (x : ℝ) :
    0 ≤ coarseCellInd hl hJ₀ α x ∧ coarseCellInd hl hJ₀ α x ≤ 1 := by
  unfold coarseCellInd Set.indicator
  split_ifs <;> norm_num

theorem coarseCellSet_subset_Icc {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    coarseCellSet hl hJ₀ α ⊆ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun _ hx =>
  ⟨le_trans (coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1 hx.1.le,
   le_trans hx.2 (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩

theorem coarseCellSet_disjoint {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {α β : Fin J₀} (hne : α ≠ β) :
    Disjoint (coarseCellSet hl hJ₀ α) (coarseCellSet hl hJ₀ β) := by
  rw [Set.disjoint_left]
  intro x hxα hxβ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt ≤ coarseEndpoint hl hJ₀ β.val β.isLt.le := by
      by_cases heq : α.val + 1 = β.val
      · exact le_of_eq (by simp only [heq])
      · exact (coarseEndpoint_strictMono hl hJ₀ α.isLt β.isLt.le (by omega)).le
    linarith [hxα.2, hxβ.1]
  · have hle : coarseEndpoint hl hJ₀ (β.val + 1) β.isLt ≤ coarseEndpoint hl hJ₀ α.val α.isLt.le := by
      by_cases heq : β.val + 1 = α.val
      · exact le_of_eq (by simp only [heq])
      · exact (coarseEndpoint_strictMono hl hJ₀ β.isLt α.isLt.le (by omega)).le
    linarith [hxβ.2, hxα.1]

theorem coarseCellInd_mul_eq_ite {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α β : Fin J₀) (x : ℝ) :
    coarseCellInd hl hJ₀ α x * coarseCellInd hl hJ₀ β x =
      if α = β then coarseCellInd hl hJ₀ α x else 0 := by
  by_cases h : α = β
  · subst h; rw [if_pos rfl]
    unfold coarseCellInd Set.indicator; split_ifs <;> ring
  · rw [if_neg h]
    unfold coarseCellInd Set.indicator
    split_ifs with h1 h2
    · exact absurd h2 (Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ h) h1)
    · ring
    · ring
    · ring

theorem qLaw_integral_eq_density {lam : ℝ} (hl : 0 < lam) (g : ℝ → ℝ) :
    (∫ x, g x ∂(qLaw hl : Measure ℝ)) = ∫ x, g x * bohrRawQDensity lam x := by
  have hρc : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hρn : ∀ x, 0 ≤ bohrRawQDensity lam x := fun x => by
    by_cases hx : |x| < bohrRawRadius lam
    · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hx)]
  change (∫ x, g x ∂(volume.withDensity fun y => ENNReal.ofReal (bohrRawQDensity lam y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hρc.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρn _), smul_eq_mul, mul_comm (bohrRawQDensity lam _)]

theorem qLaw_singleton_zero {lam : ℝ} (hl : 0 < lam) (c : ℝ) :
    (qLaw hl : Measure ℝ) {c} = 0 := by
  change volume.withDensity (fun y => ENNReal.ofReal (bohrRawQDensity lam y)) {c} = 0
  rw [withDensity_apply _ (measurableSet_singleton c)]
  simp [Measure.restrict_singleton]

theorem integral_coarseCellInd_mul {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α : Fin J₀) (g : ℝ → ℝ) :
    (∫ x, coarseCellInd hl hJ₀ α x * g x ∂(qLaw hl : Measure ℝ)) =
      ∫ x in coarseEndpoint hl hJ₀ α.val α.isLt.le..coarseEndpoint hl hJ₀ (α.val + 1) α.isLt,
        g x * bohrRawQDensity lam x := by
  have hle : coarseEndpoint hl hJ₀ α.val α.isLt.le ≤ coarseEndpoint hl hJ₀ (α.val + 1) α.isLt :=
    (coarseEndpoint_strictMono hl hJ₀ α.isLt.le α.isLt (Nat.lt_succ_self _)).le
  rw [qLaw_integral_eq_density hl, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold coarseCellInd coarseCellSet Set.indicator
  by_cases h : x ∈ Set.Ioc (coarseEndpoint hl hJ₀ α.val α.isLt.le) (coarseEndpoint hl hJ₀ (α.val + 1) α.isLt)
  · simp only [h, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte, zero_mul]

theorem integral_coarseCellInd {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    (∫ x, coarseCellInd hl hJ₀ α x ∂(qLaw hl : Measure ℝ)) = (J₀ : ℝ)⁻¹ := by
  have h1 := integral_coarseCellInd_mul hl hJ₀ α (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul] at h1
  rw [h1]
  have hm := coarseCellAvg_mass_one hl hJ₀ α
  have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
  field_simp [hJ₀ne] at hm ⊢
  linarith

/-- Pointwise a.e. convergence `coarseBump hl hJ₀ α (1 / (n + 1)) → coarseCellInd hl hJ₀ α` under `qLaw hl`. -/
theorem coarseBump_tendsto_coarseCellInd_ae {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α : Fin J₀) :
    ∀ᵐ x ∂(qLaw hl : Measure ℝ),
      Tendsto (fun n : ℕ => singleTestExt hl (coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) x)
        atTop (𝓝 (coarseCellInd hl hJ₀ α x)) := by
  let a := coarseEndpoint hl hJ₀ α.val α.isLt.le
  let b := coarseEndpoint hl hJ₀ (α.val + 1) α.isLt
  have hne_a : ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ≠ a := by
    rw [ae_iff]; simpa [Set.setOf_eq_eq_singleton] using qLaw_singleton_zero hl a
  have hne_b : ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ≠ b := by
    rw [ae_iff]; simpa [Set.setOf_eq_eq_singleton] using qLaw_singleton_zero hl b
  filter_upwards [qLaw_ae_mem_Icc hl, hne_a, hne_b] with x hx hxa hxb
  have hpx : (SourceLimit.point hl x).val = x := by
    simp only [SourceLimit.point, Set.projIcc_of_mem _ hx]
  by_cases hmem : x ∈ coarseCellSet hl hJ₀ α
  · have hxa_lt : a < x := hmem.1
    have hxb_lt : x < b := lt_of_le_of_ne hmem.2 hxb
    have hη : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hxa_lt) (sub_pos.mpr hxb_lt)
    have hev : ∀ᶠ n : ℕ in atTop,
        singleTestExt hl (coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) x = 1 := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη] with n hn
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hleft : α.val = 0 ∨ a + 1 / ((n : ℝ) + 1) ≤ (SourceLimit.point hl x).val := by
        right; rw [hpx]; linarith [hn.trans_le (min_le_left _ _)]
      have hright : α.val + 1 = J₀ ∨ (SourceLimit.point hl x).val ≤ b - 1 / ((n : ℝ) + 1) := by
        right; rw [hpx]; linarith [hn.trans_le (min_le_right _ _)]
      exact coarseBump_eq_one_inside hl hJ₀ α hδ hleft hright
    rw [coarseCellInd, Set.indicator_of_mem hmem]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · rw [coarseCellInd, Set.indicator_of_notMem hmem]
    have hnot : ¬ (a < x ∧ x ≤ b) := hmem
    rw [not_and_or] at hnot
    rcases hnot with hle | hgt
    · push_neg at hle
      have hlt : x < a := lt_of_le_of_ne hle hxa
      have hα0 : α.val ≠ 0 := by
        intro h0
        have ha0 : a = -bohrRawRadius lam := by
          dsimp only [a]; rw [show coarseEndpoint hl hJ₀ α.val α.isLt.le = coarseEndpoint hl hJ₀ 0 (Nat.zero_le J₀) by congr 1]
          exact coarseEndpoint_zero hl hJ₀
        linarith [hx.1, ha0]
      have hev : ∀ᶠ n : ℕ in atTop,
          singleTestExt hl (coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) x = 0 := by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hlt)] with n hn
        exact coarseBump_eq_zero_left hl hJ₀ α (by positivity) hα0 (by rw [hpx]; linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · push_neg at hgt
      have hαtop : α.val + 1 ≠ J₀ := by
        intro htop
        have hb0 : b = bohrRawRadius lam := by
          dsimp only [b]; rw [show coarseEndpoint hl hJ₀ (α.val + 1) α.isLt = coarseEndpoint hl hJ₀ J₀ le_rfl by congr 1]
          exact coarseEndpoint_top hl hJ₀
        linarith [hx.2, hb0]
      have hev : ∀ᶠ n : ℕ in atTop,
          singleTestExt hl (coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) x = 0 := by
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hgt)] with n hn
        exact coarseBump_eq_zero_right hl hJ₀ α (by positivity) hαtop (by rw [hpx]; linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- **Exact coarse-cell indicator `RootedCactus` expansion of `nativeCoarseMoment`:**
for every `J₀ > 0`, every `k : ℕ`, and every label tuple `αs : Fin k → Fin J₀`,
`nativeCoarseMoment hl hJ₀ (List.ofFn αs) = ∑ T : RootedCactus k, nativeCactusVal hl (nativeQCumulantDensity hl) T (coarseCellInd hl hJ₀ ∘ αs)`. -/
theorem nativeCoarseMoment_eq_sum_cactus {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (αs : Fin k → Fin J₀) :
    nativeCoarseMoment hl hJ₀ (List.ofFn αs) =
      ((∑ T : RootedCactus k,
        nativeCactusVal hl (nativeQCumulantDensity hl) T
          (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℝ) : ℂ) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hlim1 := nativeContinuousWordMean_bump_tendsto hl hJ₀ (List.ofFn αs)
  have hrew : (fun n : ℕ =>
      nativeContinuousWordMean hl ((List.ofFn αs).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1)))) =
      fun n : ℕ => ((∑ T : RootedCactus k,
        nativeCactusVal hl (nativeQCumulantDensity hl) T
          (fun i x => singleTestExt hl (coarseBump hl hJ₀ (αs i) (1 / ((n : ℝ) + 1))) x) : ℝ) : ℂ) := by
    funext n
    rw [List.map_ofFn]
    exact nativeContinuousWordMean_eq_sum_cactus hl (fun i => coarseBump hl hJ₀ (αs i) (1 / ((n : ℝ) + 1)))
  rw [hrew] at hlim1
  have hlim2 : Tendsto (fun n : ℕ => ((∑ T : RootedCactus k,
      nativeCactusVal hl (nativeQCumulantDensity hl) T
        (fun i x => singleTestExt hl (coarseBump hl hJ₀ (αs i) (1 / ((n : ℝ) + 1))) x) : ℝ) : ℂ))
      atTop (𝓝 (((∑ T : RootedCactus k,
        nativeCactusVal hl (nativeQCumulantDensity hl) T
          (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℝ) : ℂ))) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine tendsto_finset_sum Finset.univ fun T _ => ?_
    let MK : ℝ := ‖recKernelTest hl‖ + 1
    have hMK : 0 ≤ MK := by dsimp [MK]; linarith [norm_nonneg (recKernelTest hl)]
    have hH_cont : ContinuousOn (fun p : ℝ × ℝ => nativeHkerKernel lam p.1 p.2) (I ×ˢ I) := by
      have h2 : Continuous (fun p : ℝ × ℝ => recKernelTest hl (SourceLimit.point hl p.1, SourceLimit.point hl p.2)) :=
        (recKernelTest hl).continuous.comp (continuous_projIcc.prodMap continuous_projIcc)
      refine h2.continuousOn.congr fun p hp => ?_
      simp [recKernelTest, recKernel, nativeHkerKernel, SourceLimit.point,
        Set.projIcc_of_mem _ hp.1, Set.projIcc_of_mem _ hp.2]
    have hK_bd : ∀ x ∈ I, ∀ y ∈ I, |nativeHkerKernel lam x y| ≤ MK := fun x hx y hy => by
      have heq : nativeHkerKernel lam x y = recKernelTest hl (SourceLimit.point hl x, SourceLimit.point hl y) := by
        simp [recKernelTest, recKernel, nativeHkerKernel, SourceLimit.point,
          Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]
      rw [heq]; exact ((recKernelTest hl).norm_coe_le_norm _).trans (by dsimp [MK]; linarith)
    obtain ⟨B_T, _, hnm, _, hnbd, _, hlim_ae⟩ :=
      nativeCactusCondFnEdge_tendsto_dom hl (nativeBCumulantDensity hl) (nativeBCumulantDensity_continuousOn hl)
        T (fun _ _ => nativeHkerKernel lam) (fun _ => nativeHkerKernel lam)
        (fun n i x => singleTestExt hl (coarseBump hl hJ₀ (αs i) (1 / ((n : ℝ) + 1))) x)
        (fun i x => coarseCellInd hl hJ₀ (αs i) x) MK 1 hMK zero_le_one
        (fun _ _ => hH_cont) (fun _ => hH_cont)
        (fun _ _ => hK_bd) (fun _ => hK_bd) (fun _ _ _ _ _ => tendsto_const_nhds)
        (fun n i => (singleTestExt_continuous hl _).aestronglyMeasurable)
        (fun i => (coarseCellInd_measurable hl hJ₀ (αs i)).aestronglyMeasurable)
        (fun n i x _ => (singleTestExt_abs_le hl _ x).trans (coarseBump_norm_le_one hl hJ₀ _ _))
        (fun i x _ => by
          have hb := coarseCellInd_bounds hl hJ₀ (αs i) x
          rw [abs_of_nonneg hb.1]; exact hb.2)
        (fun i => coarseBump_tendsto_coarseCellInd_ae hl hJ₀ (αs i))
    simp_rw [← nativeCactusVal_edgeMul_nativeQ hl T,
      ← nativeCactusValEdge_const hl (nativeBCumulantDensity hl) (nativeHkerKernel lam) T]
    unfold nativeCactusValEdge
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_T) hnm (integrable_const B_T)
      (fun n => (qLaw_ae_mem_Icc hl).mono fun x₀ hx₀ => by rw [Real.norm_eq_abs]; exact hnbd n x₀ hx₀) hlim_ae
  exact tendsto_nhds_unique hlim1 hlim2

end CoarseIndicatorCactus

/-! ### Section 3: `supSliceL1` Submultiplicativity, Smooth Conditional Functions, and `O(d₀²)` Array Bounds -/

section CoarseNativeCactusBounds

private theorem pow_mul_inv_pow_pred {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) :
    x ^ n * (x⁻¹ ^ (n - 1)) = x := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]

private theorem nativeCactusCondFn_of_zero {lam : ℝ} (hl : 0 < lam)
    (c : {k : ℕ} → (Fin k → ℝ) → ℝ) {g : ℕ} (hg : g = 0)
    (T : RootedCactus g) (F : Fin g → ℝ → ℝ) (x : ℝ) :
    nativeCactusCondFn hl c T F x = 1 := by
  subst hg; cases T; simp [nativeCactusCondFn]

theorem nativeQCumulantDensity_continuousOn {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    ContinuousOn (nativeQCumulantDensity hl : (Fin k → ℝ) → ℝ)
      (Set.pi Set.univ fun _ : Fin k => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  rw [Metric.continuousOn_iff]
  intro xs hxs ε hε
  let L : ℝ := ((1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam) * (nativeQCumulant_chebRep hl k).norm
  have hL : 0 ≤ L := by
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hnorm : 0 ≤ (nativeQCumulant_chebRep hl k).norm :=
      (nativeQCumulant_chebRep hl k).norm_nonneg (by linarith [chebR_gt_one hl])
    positivity
  refine ⟨ε / (L * (k : ℝ) + 1), by positivity, fun ys hys hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := nativeQCumulantDensity_lipschitz hl (fun i => hxs i (Set.mem_univ _)) (fun i => hys i (Set.mem_univ _))
  have hsum : (∑ i : Fin k, |xs i - ys i|) ≤ (k : ℝ) * dist ys xs := by
    calc ∑ i : Fin k, |xs i - ys i|
        ≤ ∑ _i : Fin k, dist ys xs := Finset.sum_le_sum fun i _ => by
          rw [abs_sub_comm]; exact (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist ys xs i)
      _ = (k : ℝ) * dist ys xs := by simp
  have hL_lt : L * (k : ℝ) * dist ys xs < ε := by
    have hden : 0 < L * (k : ℝ) + 1 := by positivity
    have h1 : L * (k : ℝ) * dist ys xs ≤ (L * (k : ℝ) + 1) * dist ys xs := by
      have : 0 ≤ dist ys xs := dist_nonneg
      nlinarith
    have h2 : (L * (k : ℝ) + 1) * dist ys xs < (L * (k : ℝ) + 1) * (ε / (L * (k : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hdist hden
    have h3 : (L * (k : ℝ) + 1) * (ε / (L * (k : ℝ) + 1)) = ε := mul_div_cancel₀ ε hden.ne'
    linarith
  have h4 : |nativeQCumulantDensity hl xs - nativeQCumulantDensity hl ys| ≤ L * (k : ℝ) * dist ys xs := by
    calc _ ≤ L * ∑ i : Fin k, |xs i - ys i| := hlip
      _ ≤ L * ((k : ℝ) * dist ys xs) := mul_le_mul_of_nonneg_left hsum hL
      _ = L * (k : ℝ) * dist ys xs := by ring
  rw [abs_sub_comm] at h4
  exact h4.trans_lt hL_lt

/-- `outerBlockLabels V αs 0 = αs 0` whenever `0 ∈ V`. -/
theorem outerBlockLabels_zero {J₀ k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (αs : Fin (k + 1) → Fin J₀) :
    outerBlockLabels V αs ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ = αs ⟨0, Nat.succ_pos k⟩ := by
  unfold outerBlockLabels
  rw [outerIdx_zero_eq_zero V h0]

/-- `gapSubword V αs s 0 = αs (gapLeftIdx V s hpos)` for every nonempty gap `s`. -/
theorem gapSubword_zero {J₀ k : ℕ} (V : Finset (Fin k)) (αs : Fin k → Fin J₀)
    (s : Fin V.card) (hpos : 0 < gapLen V s) :
    gapSubword V αs s ⟨0, hpos⟩ = αs (gapLeftIdx V s hpos) := by
  unfold gapSubword gapLeftIdx
  congr 1

/-- `gapRightIdx` equals `outerIdx V (finCycNext s)` whenever `0 ∈ V`. -/
theorem gapRightIdx_eq_outerIdx_finCycNext {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) (s : Fin V.card) :
    gapRightIdx (Nat.succ_pos k) V s = outerIdx V (finCycNext s) := by
  unfold gapRightIdx
  by_cases hs : s.val + 1 < V.card
  · rw [dif_pos hs]
    congr 1; apply Fin.ext; unfold finCycNext; dsimp only; exact (Nat.mod_eq_of_lt hs).symm
  · rw [dif_neg hs]
    have htop : s.val + 1 = V.card := by have := s.isLt; omega
    have hnext : finCycNext s = ⟨0, Finset.card_pos.mpr ⟨_, h0⟩⟩ := by
      apply Fin.ext; unfold finCycNext; dsimp only; rw [htop, Nat.mod_self]
    rw [hnext, outerIdx_zero_eq_zero V h0]

/-- Exact block-plus-gap size identity `V.card + ∑ s, gapLen V s = k + 1` whenever `0 ∈ V`. -/
theorem card_add_sum_gapLen {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) :
    V.card + ∑ s : Fin V.card, gapLen V s = k + 1 := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hsum : ∀ (m : ℕ) (hm : m ≤ V.card),
      ∑ s : Fin m, (gapEnd V ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ -
        gapStart V ⟨s.val, lt_of_lt_of_le s.isLt hm⟩) =
        (if hlt : m < V.card then (outerIdx V ⟨m, hlt⟩).val else k + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, dif_pos hr]
      exact (congrArg Fin.val (outerIdx_zero_eq_zero V h0)).symm
    | succ r ihr =>
      intro hrle
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihr (Nat.le_of_succ_le hrle), dif_pos (Nat.lt_of_succ_le hrle)]
      have hstart : gapStart V ⟨r, hrle⟩ = (outerIdx V ⟨r, hrle⟩).val := rfl
      have hlt_ge : gapStart V ⟨r, hrle⟩ < gapEnd V ⟨r, hrle⟩ := gapStart_lt_gapEnd V ⟨r, hrle⟩
      have hend : gapEnd V ⟨r, hrle⟩ = if hlt : r + 1 < V.card then (outerIdx V ⟨r + 1, hlt⟩).val else k + 1 := rfl
      rw [← hstart, ← hend]
      omega
  have htot := hsum V.card le_rfl
  rw [dif_neg (lt_irrefl _)] at htot
  have hrew : V.card + ∑ s : Fin V.card, gapLen V s =
      ∑ s : Fin V.card, (gapEnd V s - gapStart V s) := by
    have h1 : V.card + ∑ s : Fin V.card, gapLen V s =
        (∑ _s : Fin V.card, (1 : ℕ)) + ∑ s : Fin V.card, gapLen V s := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hlt := gapStart_lt_gapEnd V s
    unfold gapLen; omega
  rw [hrew, htot]

/-- Every gap of `Finset.univ : Finset (Fin (k + 1))` has length `0`. -/
theorem outerIdx_univ {k : ℕ} (s : Fin (Finset.univ : Finset (Fin (k + 1))).card) :
    (outerIdx (Finset.univ : Finset (Fin (k + 1))) s).val = s.val := by
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  have hmono : StrictMono (fun t : Fin (k + 1) => outerIdx (Finset.univ : Finset (Fin (k + 1))) (t.cast hcard.symm)) :=
    fun a b hab => outerIdx_strictMono _ hab
  have hid : ∀ t : Fin (k + 1), (outerIdx (Finset.univ : Finset (Fin (k + 1))) (t.cast hcard.symm)).val = t.val := by
    intro t
    have h1 : t.val ≤ (outerIdx (Finset.univ : Finset (Fin (k + 1))) (t.cast hcard.symm)).val :=
      hmono.id_le t
    have h2 : ∀ r : ℕ, (hr : r < k + 1) →
        (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r, hr⟩ : Fin (k + 1)).cast hcard.symm)).val ≤ r := by
      intro r hr
      have hstep : ∀ d : ℕ, (hd : r + d < k + 1) →
          (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r, hr⟩ : Fin (k + 1)).cast hcard.symm)).val + d ≤
            (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r + d, hd⟩ : Fin (k + 1)).cast hcard.symm)).val := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d' ihd =>
          intro hd
          have hprev := ihd (by omega)
          have hlt : (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r + d', by omega⟩ : Fin (k + 1)).cast hcard.symm)).val <
              (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r + (d' + 1), hd⟩ : Fin (k + 1)).cast hcard.symm)).val :=
            hmono (show (⟨r + d', by omega⟩ : Fin (k + 1)) < ⟨r + (d' + 1), hd⟩ from by simp [Fin.lt_iff_val_lt_val])
          omega
      have htop := hstep (k - r) (by omega)
      have hlt_k := (outerIdx (Finset.univ : Finset (Fin (k + 1))) ((⟨r + (k - r), by omega⟩ : Fin (k + 1)).cast hcard.symm)).isLt
      omega
    exact le_antisymm (h2 t.val t.isLt) h1
  simpa using hid (s.cast hcard)

theorem gapLen_univ {k : ℕ} (s : Fin (Finset.univ : Finset (Fin (k + 1))).card) :
    gapLen (Finset.univ : Finset (Fin (k + 1))) s = 0 := by
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  unfold gapLen gapStart gapEnd
  rw [outerIdx_univ]
  split_ifs with hs
  · rw [outerIdx_univ]; dsimp only; omega
  · have := s.isLt; omega

/-- The single-block rooted cactus of degree `k + 1` (`V = Finset.univ`). -/
def singleBlockCactus (k : ℕ) : RootedCactus (k + 1) :=
  RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
    cast (by rw [gapLen_univ s]) RootedCactus.empty

/-- Bijection splitting `αs : Fin (k + 1) → Fin J₀` into outer labels and gap subwords for `V ∋ 0`. -/
def splitLabelsEquiv {J₀ k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) :
    (Fin (k + 1) → Fin J₀) ≃
      (Fin V.card → Fin J₀) × (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀) where
  toFun αs := (outerBlockLabels V αs, fun s => gapSubword V αs s)
  invFun p i :=
    if hi : i ∈ V then
      p.1 (Classical.choose (exists_outerIdx_of_mem V hi))
    else
      p.2 (Classical.choose (exists_gap_of_not_mem V h0 hi))
        ⟨i.val - gapStart V (Classical.choose (exists_gap_of_not_mem V h0 hi)) - 1, by
          have ht := Classical.choose_spec (exists_gap_of_not_mem V h0 hi)
          unfold gapLen; omega⟩
  left_inv αs := by
    funext i
    dsimp only
    by_cases hi : i ∈ V
    · rw [dif_pos hi]
      unfold outerBlockLabels
      rw [Classical.choose_spec (exists_outerIdx_of_mem V hi)]
    · rw [dif_neg hi]
      unfold gapSubword
      have ht := Classical.choose_spec (exists_gap_of_not_mem V h0 hi)
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨β, γ⟩
    refine Prod.ext ?_ ?_
    · funext s
      dsimp only [outerBlockLabels]
      have hmem : outerIdx V s ∈ V := outerIdx_mem V s
      rw [dif_pos hmem]
      congr 1
      exact (outerIdx_strictMono V).injective (Classical.choose_spec (exists_outerIdx_of_mem V hmem))
    · funext s u
      dsimp only [gapSubword]
      let i : Fin (k + 1) := ⟨gapStart V s + 1 + u.val, by
        have := gapEnd_le V s; have := u.isLt; unfold gapLen at *; omega⟩
      have hnot : i ∉ V := by
        intro hmem
        obtain ⟨s', hs'⟩ := exists_outerIdx_of_mem V hmem
        have hv : (outerIdx V s').val = gapStart V s + 1 + u.val := congrArg Fin.val hs'
        have hlt_ge := gapStart_lt_gapEnd V s
        have hu_lt := u.isLt; unfold gapLen at hu_lt
        have hts' : s < s' := (outerIdx_strictMono V).lt_iff_lt.mp (by dsimp [gapStart] at hv; omega)
        have hlt_card : s.val + 1 < V.card := by have := s'.isLt; omega
        have hge_val : gapEnd V s = (outerIdx V ⟨s.val + 1, hlt_card⟩).val := by
          unfold gapEnd; rw [dif_pos hlt_card]
        have hle_s' : (outerIdx V ⟨s.val + 1, hlt_card⟩).val ≤ (outerIdx V s').val :=
          (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hlt_card⟩ : Fin V.card) ≤ s' from hts')
        omega
      rw [dif_neg hnot]
      let t := Classical.choose (exists_gap_of_not_mem V h0 hnot)
      have ht : gapStart V t < i.val ∧ i.val < gapEnd V t :=
        Classical.choose_spec (exists_gap_of_not_mem V h0 hnot)
      have hts : t = s := by
        by_contra hne
        have hu_lt := u.isLt; unfold gapLen at hu_lt
        have hi_lt : i.val < gapEnd V s := by dsimp [i]; have := gapStart_lt_gapEnd V s; omega
        have hi_gt : gapStart V s < i.val := by dsimp [i]; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hge : gapEnd V t ≤ gapStart V s := by
            unfold gapEnd; rw [dif_pos (by have := s.isLt; omega)]
            exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := s.isLt; omega⟩ : Fin V.card) ≤ s from hlt)
          omega
        · have hge : gapEnd V s ≤ gapStart V t := by
            unfold gapEnd; rw [dif_pos (by have := t.isLt; omega)]
            exact (outerIdx_strictMono V).monotone (show (⟨s.val + 1, by have := t.isLt; omega⟩ : Fin V.card) ≤ t from hgt)
          omega
      have hcongr : ∀ (a b : Fin V.card) (hab : a = b) (u1 : Fin (gapLen V a)) (u2 : Fin (gapLen V b)),
          u1.val = u2.val → γ a u1 = γ b u2 := fun a b hab u1 u2 hv => by subst hab; congr 1; exact Fin.ext hv
      exact hcongr t s hts _ u (by change gapStart V s + 1 + u.val - gapStart V t - 1 = u.val; rw [hts]; omega)

/-- Slice-`L¹` norm of a coarse array `A : (Fin k → Fin J₀) → ℂ` at fixed root label `α₀`. -/
def sliceL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) (α₀ : Fin J₀) : ℝ :=
  ((J₀ : ℝ)⁻¹ ^ (k - 1)) *
    ∑ αs ∈ Finset.univ.filter (fun αs : Fin k → Fin J₀ => ∀ hk : 0 < k, αs ⟨0, hk⟩ = α₀),
      ‖A αs‖

/-- Uniform slice-`L¹` norm `sup_{α₀} sliceL1 A α₀`. -/
def supSliceL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ₀⟩⟩) (sliceL1 hJ₀ A)

/-- Normalized full `L¹` norm `J₀^{-k} ∑ αs, ‖A αs‖`. -/
def weightedL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) : ℝ :=
  ((J₀ : ℝ)⁻¹ ^ k) * ∑ αs : Fin k → Fin J₀, ‖A αs‖

theorem sliceL1_nonneg {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) (α₀ : Fin J₀) :
    0 ≤ sliceL1 hJ₀ A α₀ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem supSliceL1_nonneg {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) :
    0 ≤ supSliceL1 hJ₀ A :=
  (sliceL1_nonneg hJ₀ A ⟨0, hJ₀⟩).trans (Finset.le_sup' (sliceL1 hJ₀ A) (Finset.mem_univ _))

theorem sliceL1_le_supSliceL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) (α₀ : Fin J₀) :
    sliceL1 hJ₀ A α₀ ≤ supSliceL1 hJ₀ A :=
  Finset.le_sup' (sliceL1 hJ₀ A) (Finset.mem_univ α₀)

theorem supSliceL1_le_iff {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) {C : ℝ} :
    supSliceL1 hJ₀ A ≤ C ↔ ∀ α₀ : Fin J₀, sliceL1 hJ₀ A α₀ ≤ C := by
  unfold supSliceL1
  simp [Finset.sup'_le_iff]

theorem supSliceL1_add_le {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A B : (Fin k → Fin J₀) → ℂ) :
    supSliceL1 hJ₀ (fun αs => A αs + B αs) ≤ supSliceL1 hJ₀ A + supSliceL1 hJ₀ B := by
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  calc ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, ‖A αs + B αs‖
      ≤ ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, (‖A αs‖ + ‖B αs‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun αs _ => norm_add_le _ _) (by positivity)
    _ = sliceL1 hJ₀ A α₀ + sliceL1 hJ₀ B α₀ := by rw [Finset.sum_add_distrib, mul_add]; rfl
    _ ≤ supSliceL1 hJ₀ A + supSliceL1 hJ₀ B :=
        add_le_add (sliceL1_le_supSliceL1 hJ₀ A α₀) (sliceL1_le_supSliceL1 hJ₀ B α₀)

theorem supSliceL1_sub_le {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A B : (Fin k → Fin J₀) → ℂ) :
    supSliceL1 hJ₀ (fun αs => A αs - B αs) ≤ supSliceL1 hJ₀ A + supSliceL1 hJ₀ B := by
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  calc ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, ‖A αs - B αs‖
      ≤ ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, (‖A αs‖ + ‖B αs‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun αs _ => norm_sub_le _ _) (by positivity)
    _ = sliceL1 hJ₀ A α₀ + sliceL1 hJ₀ B α₀ := by rw [Finset.sum_add_distrib, mul_add]; rfl
    _ ≤ supSliceL1 hJ₀ A + supSliceL1 hJ₀ B :=
        add_le_add (sliceL1_le_supSliceL1 hJ₀ A α₀) (sliceL1_le_supSliceL1 hJ₀ B α₀)

theorem supSliceL1_sub_comm {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A B : (Fin k → Fin J₀) → ℂ) :
    supSliceL1 hJ₀ (fun αs => A αs - B αs) = supSliceL1 hJ₀ (fun αs => B αs - A αs) := by
  unfold supSliceL1 sliceL1
  congr 1; funext α₀; congr 1
  refine Finset.sum_congr rfl fun αs _ => norm_sub_rev _ _

theorem supSliceL1_finset_sum_le {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → (Fin k → Fin J₀) → ℂ) :
    supSliceL1 hJ₀ (fun αs => ∑ i ∈ S, F i αs) ≤ ∑ i ∈ S, supSliceL1 hJ₀ (F i) := by
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  calc ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, ‖∑ i ∈ S, F i αs‖
      ≤ ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ _, ∑ i ∈ S, ‖F i αs‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun αs _ => norm_sum_le _ _) (by positivity)
    _ = ∑ i ∈ S, sliceL1 hJ₀ (F i) α₀ := by
        rw [Finset.sum_comm, Finset.mul_sum]; rfl
    _ ≤ ∑ i ∈ S, supSliceL1 hJ₀ (F i) :=
        Finset.sum_le_sum fun i _ => sliceL1_le_supSliceL1 hJ₀ (F i) α₀

theorem supSliceL1_le_of_pointwise {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ αs, ‖A αs‖ ≤ M) :
    supSliceL1 hJ₀ A ≤ M := by
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  cases k with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, one_mul]
    have hcard : (Finset.univ.filter (fun αs : Fin 0 → Fin J₀ => ∀ hk : 0 < 0, αs ⟨0, hk⟩ = α₀)).card = 1 := by
      simp
    calc ∑ αs ∈ _, ‖A αs‖
        ≤ ∑ _αs ∈ _, M := Finset.sum_le_sum fun αs _ => hA αs
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_one, one_mul]
  | succ k' =>
    have hcard : (Finset.univ.filter (fun αs : Fin (k' + 1) → Fin J₀ =>
        ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀)).card = J₀ ^ k' := by
      let e : (Fin k' → Fin J₀) ≃ {αs : Fin (k' + 1) → Fin J₀ // ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀} :=
        { toFun := fun g => ⟨Fin.cons α₀ g, fun _ => rfl⟩
          invFun := fun f => fun i => f.1 i.succ
          left_inv := fun g => by funext i; simp
          right_inv := fun f => Subtype.ext (by
            funext i; refine Fin.cases ?_ (fun j => rfl) i; exact (f.2 (Nat.succ_pos k')).symm) }
      have h1 := Fintype.card_congr e
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
      have h2 : Fintype.card {αs : Fin (k' + 1) → Fin J₀ // ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀} =
          (Finset.univ.filter (fun αs : Fin (k' + 1) → Fin J₀ => ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀)).card :=
        Fintype.card_subtype _
      omega
    have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
    calc ((J₀ : ℝ)⁻¹ ^ (k' + 1 - 1)) * ∑ αs ∈ _, ‖A αs‖
        ≤ ((J₀ : ℝ)⁻¹ ^ k') * ∑ _αs ∈ _, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun αs _ => hA αs) (by positivity)
      _ = ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ k' * M) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
      _ = M := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hJ₀ne, one_pow, one_mul]

/-- `weightedL1 ≤ supSliceL1` for every `k ≥ 1` (and for `k = 0`). -/
theorem weightedL1_le_supSliceL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (A : (Fin k → Fin J₀) → ℂ) :
    weightedL1 hJ₀ A ≤ supSliceL1 hJ₀ A := by
  cases k with
  | zero =>
    unfold weightedL1
    have h := sliceL1_le_supSliceL1 hJ₀ A ⟨0, hJ₀⟩
    simpa [sliceL1] using h
  | succ k' =>
    unfold weightedL1
    have hpart : ∑ αs : Fin (k' + 1) → Fin J₀, ‖A αs‖ =
        ∑ α₀ : Fin J₀, ∑ αs ∈ Finset.univ.filter
          (fun αs : Fin (k' + 1) → Fin J₀ => ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀), ‖A αs‖ := by
      have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun αs : Fin (k' + 1) → Fin J₀ => αs ⟨0, Nat.succ_pos k'⟩)
        (fun _ _ => Finset.mem_univ _) (fun αs => ‖A αs‖)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun α₀ _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext αs; simp [Nat.succ_pos]
    rw [hpart, pow_succ', mul_assoc, Finset.mul_sum]
    have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
    calc (J₀ : ℝ)⁻¹ * ∑ α₀ : Fin J₀, ((J₀ : ℝ)⁻¹ ^ k' * ∑ αs ∈ _, ‖A αs‖)
        = (J₀ : ℝ)⁻¹ * ∑ α₀ : Fin J₀, sliceL1 hJ₀ A α₀ := rfl
      _ ≤ (J₀ : ℝ)⁻¹ * ∑ _α₀ : Fin J₀, supSliceL1 hJ₀ A :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α₀ _ => sliceL1_le_supSliceL1 hJ₀ A α₀) (by positivity)
      _ = supSliceL1 hJ₀ A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hJ₀ne, one_mul]

/-- Adding one `normEqFactor` multiplies `weightedL1` by at most `J₀`. -/
theorem weightedL1_normEqFactor_mul_le {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (a b : Fin k) (A : (Fin k → Fin J₀) → ℂ) :
    weightedL1 hJ₀ (fun αs => normEqFactor J₀ αs a b * A αs) ≤
      (J₀ : ℝ) * supSliceL1 hJ₀ A := by
  have h1 : weightedL1 hJ₀ (fun αs => normEqFactor J₀ αs a b * A αs) ≤ (J₀ : ℝ) * weightedL1 hJ₀ A := by
    unfold weightedL1
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) J₀)) k)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun αs _ => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold normEqFactor
    split_ifs
    · simp
    · simp
  exact h1.trans (mul_le_mul_of_nonneg_left (weightedL1_le_supSliceL1 hJ₀ A) (Nat.cast_nonneg _))

/-- Root-block tree product combining an outer array `A` and child gap arrays `B s`. -/
def treeProd {J₀ k : ℕ} (V : Finset (Fin (k + 1))) (A : (Fin V.card → Fin J₀) → ℂ)
    (B : ∀ s : Fin V.card, (Fin (gapLen V s) → Fin J₀) → ℂ)
    (αs : Fin (k + 1) → Fin J₀) : ℂ :=
  A (outerBlockLabels V αs) *
    ∏ s : Fin V.card,
      if hpos : 0 < gapLen V s then
        normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
        B s (gapSubword V αs s)
      else 1

/-- **Submultiplicativity of `supSliceL1` over `treeProd` (exact cancellation of all `J₀` factors)!** -/
theorem supSliceL1_treeProd_le {J₀ k : ℕ} (hJ₀ : 0 < J₀)
    (V : Finset (Fin (k + 1))) (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (A : (Fin V.card → Fin J₀) → ℂ)
    (B : ∀ s : Fin V.card, (Fin (gapLen V s) → Fin J₀) → ℂ) :
    supSliceL1 hJ₀ (treeProd V A B) ≤
      supSliceL1 hJ₀ A *
        ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  -- Rewrite the filtered sum over `αs` via `splitLabelsEquiv V h0`!
  let e := splitLabelsEquiv (J₀ := J₀) V h0
  let Sα : Finset (Fin (k + 1) → Fin J₀) :=
    Finset.univ.filter (fun αs : Fin (k + 1) → Fin J₀ => ∀ hk : 0 < k + 1, αs ⟨0, hk⟩ = α₀)
  let Sβ : Finset (Fin V.card → Fin J₀) :=
    Finset.univ.filter (fun β : Fin V.card → Fin J₀ => ∀ h : 0 < V.card, β ⟨0, h⟩ = α₀)
  have hsum_eq : ∑ αs ∈ Sα, ‖treeProd V A B αs‖ =
      ∑ β ∈ Sβ, ‖A β‖ *
        ∏ s : Fin V.card,
          if hpos : 0 < gapLen V s then
            (J₀ : ℝ) * ∑ γ ∈ Finset.univ.filter
              (fun γ : Fin (gapLen V s) → Fin J₀ => ∀ h : 0 < gapLen V s, γ ⟨0, h⟩ = β (finCycNext s)),
              ‖B s γ‖
          else 1 := by
    have hbij : ∑ αs ∈ Sα, ‖treeProd V A B αs‖ =
        ∑ p ∈ Sβ ×ˢ (Finset.univ : Finset (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀)),
          ‖A p.1‖ *
            ∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                (if p.2 s ⟨0, hpos⟩ = p.1 (finCycNext s) then (J₀ : ℝ) else 0) * ‖B s (p.2 s)‖
              else 1 := by
      refine Finset.sum_bij (fun αs _ => e αs) ?_ ?_ ?_ ?_
      · intro αs hαs
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        rw [Finset.mem_filter] at hαs ⊢
        refine ⟨Finset.mem_univ _, fun _ => ?_⟩
        dsimp [e, splitLabelsEquiv]
        rw [outerBlockLabels_zero V h0]
        exact hαs.2 (Nat.succ_pos k)
      · intro a _ b _ hab; exact e.injective hab
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [Finset.mem_product, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun _ => ?_⟩
        have h1 : outerBlockLabels V (e.symm p) ⟨0, hr⟩ = (e (e.symm p)).1 ⟨0, hr⟩ := rfl
        rw [outerBlockLabels_zero V h0, e.apply_symm_apply] at h1
        rw [h1]; exact hp.1.2 hr
      · intro αs _
        simp only [treeProd, e, splitLabelsEquiv, Equiv.coe_fn_mk]
        rw [norm_mul, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        by_cases hpos : 0 < gapLen V s
        · simp only [dif_pos hpos, norm_mul, gapSubword_zero V αs s hpos,
            gapRightIdx_eq_outerIdx_finCycNext V h0 s]
          unfold normEqFactor outerBlockLabels
          split_ifs <;> simp
        · simp only [dif_neg hpos, norm_one]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    have hps := (Fintype.prod_sum (fun (s : Fin V.card) (γ : Fin (gapLen V s) → Fin J₀) =>
      if hpos : 0 < gapLen V s then
        (if γ ⟨0, hpos⟩ = β (finCycNext s) then (J₀ : ℝ) else 0) * ‖B s γ‖
      else 1)).symm
    rw [hps]
    refine Finset.prod_congr rfl fun s _ => ?_
    split_ifs with hpos
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      by_cases heq : γ ⟨0, hpos⟩ = β (finCycNext s)
      · simp [hpos, heq]
      · simp [hpos, heq]
    · simp [Nat.eq_zero_of_not_pos hpos]
  -- Bound each gap factor by `J₀^(gapLen V s) * supSliceL1 (B s)` and simplify the power of `J₀`!
  have hprod_le : ∀ β ∈ Sβ,
      (∏ s : Fin V.card,
        if hpos : 0 < gapLen V s then
          (J₀ : ℝ) * ∑ γ ∈ Finset.univ.filter
            (fun γ : Fin (gapLen V s) → Fin J₀ => ∀ h : 0 < gapLen V s, γ ⟨0, h⟩ = β (finCycNext s)),
            ‖B s γ‖
        else 1) ≤
      (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
        ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := by
    intro β _
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun s _ => by split_ifs <;> positivity) fun s _ => ?_
    split_ifs with hpos
    · have hsl : sliceL1 hJ₀ (B s) (β (finCycNext s)) ≤ supSliceL1 hJ₀ (B s) :=
        sliceL1_le_supSliceL1 hJ₀ (B s) _
      unfold sliceL1 at hsl
      have hpow_eq : (J₀ : ℝ) ^ gapLen V s * ((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) = (J₀ : ℝ) :=
        pow_mul_inv_pow_pred hJ₀pos.ne' hpos
      calc (J₀ : ℝ) * ∑ γ ∈ _, ‖B s γ‖
          = (J₀ : ℝ) ^ gapLen V s * (((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) * ∑ γ ∈ _, ‖B s γ‖) := by
              rw [← mul_assoc, hpow_eq]
        _ ≤ (J₀ : ℝ) ^ gapLen V s * supSliceL1 hJ₀ (B s) :=
              mul_le_mul_of_nonneg_left hsl (by positivity)
    · have hg0 : gapLen V s = 0 := Nat.eq_zero_of_not_pos hpos
      rw [hg0, pow_zero, mul_one]
  have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k := by
    have := card_add_sum_gapLen V h0; omega
  have hcancel : ((J₀ : ℝ)⁻¹ ^ k) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) =
      ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) := by
    have hk : ((J₀ : ℝ)⁻¹ ^ k) = ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) * ((J₀ : ℝ)⁻¹ ^ (∑ s : Fin V.card, gapLen V s)) := by
      rw [← pow_add, hpow_sum]
    rw [hk, mul_assoc, ← mul_pow, inv_mul_cancel₀ hJ₀pos.ne', one_pow, mul_one]
  change ((J₀ : ℝ)⁻¹ ^ (k + 1 - 1)) * ∑ αs ∈ Sα, ‖treeProd V A B αs‖ ≤ _
  rw [Nat.add_sub_cancel, hsum_eq]
  calc ((J₀ : ℝ)⁻¹ ^ k) * ∑ β ∈ Sβ, (‖A β‖ * ∏ s : Fin V.card, _)
      ≤ ((J₀ : ℝ)⁻¹ ^ k) * ∑ β ∈ Sβ,
          (‖A β‖ * ((J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
            ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β hβ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hprod_le β hβ) (norm_nonneg _)
    _ = (((J₀ : ℝ)⁻¹ ^ (V.card - 1)) * ∑ β ∈ Sβ, ‖A β‖) *
          ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        calc ((J₀ : ℝ)⁻¹ ^ k) * ((∑ β ∈ Sβ, ‖A β‖) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
              ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1))
            = (((J₀ : ℝ)⁻¹ ^ k) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s)) * (∑ β ∈ Sβ, ‖A β‖) *
              ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := by ring
          _ = _ := by rw [hcancel]
    _ = sliceL1 hJ₀ A α₀ * ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := rfl
    _ ≤ supSliceL1 hJ₀ A * ∏ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (B s) else 1) := by
        refine mul_le_mul_of_nonneg_right (sliceL1_le_supSliceL1 hJ₀ A α₀) ?_
        exact Finset.prod_nonneg fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one

/-- Multilinear telescoping of `treeProd V A₁ B₁ - treeProd V A₂ B₂` in `supSliceL1`! -/
theorem supSliceL1_treeProd_sub_le {J₀ k : ℕ} (hJ₀ : 0 < J₀)
    (V : Finset (Fin (k + 1))) (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (A₁ A₂ : (Fin V.card → Fin J₀) → ℂ)
    (B₁ B₂ : ∀ s : Fin V.card, (Fin (gapLen V s) → Fin J₀) → ℂ)
    (MA : ℝ) (hMA : supSliceL1 hJ₀ A₂ ≤ MA)
    (MB : Fin V.card → ℝ)
    (hMB1 : ∀ s, 0 < gapLen V s → supSliceL1 hJ₀ (B₁ s) ≤ MB s)
    (hMB2 : ∀ s, 0 < gapLen V s → supSliceL1 hJ₀ (B₂ s) ≤ MB s)
    (hMB_nn : ∀ s, 0 ≤ MB s) :
    supSliceL1 hJ₀ (fun αs => treeProd V A₁ B₁ αs - treeProd V A₂ B₂ αs) ≤
      supSliceL1 hJ₀ (fun β => A₁ β - A₂ β) *
        (∏ s : Fin V.card, (if 0 < gapLen V s then MB s else 1)) +
      MA * ∑ t : Fin V.card,
        if 0 < gapLen V t then
          supSliceL1 hJ₀ (fun γ => B₁ t γ - B₂ t γ) *
            ∏ s ∈ Finset.univ.erase t, (if 0 < gapLen V s then MB s else 1)
        else 0 := by
  have hsplit : (fun αs => treeProd V A₁ B₁ αs - treeProd V A₂ B₂ αs) =
      fun αs => treeProd V (fun β => A₁ β - A₂ β) B₁ αs +
        (treeProd V A₂ B₁ αs - treeProd V A₂ B₂ αs) := by
    funext αs; unfold treeProd; ring
  rw [hsplit]
  refine (supSliceL1_add_le hJ₀ _ _).trans (add_le_add ?_ ?_)
  · refine (supSliceL1_treeProd_le hJ₀ V h0 _ B₁).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (supSliceL1_nonneg hJ₀ _)
    refine Finset.prod_le_prod (fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one) fun s _ => ?_
    split_ifs with hpos
    · exact hMB1 s hpos
    · exact le_rfl
  · -- Telescope `B₁ → B₂` one gap `t : Fin V.card` at a time!
    let mix (m : ℕ) (s : Fin V.card) : (Fin (gapLen V s) → Fin J₀) → ℂ :=
      if s.val < m then B₂ s else B₁ s
    have htele : (fun αs => treeProd V A₂ B₁ αs - treeProd V A₂ B₂ αs) =
        fun αs => ∑ t : Fin V.card,
          (treeProd V A₂ (mix t.val) αs - treeProd V A₂ (mix (t.val + 1)) αs) := by
      funext αs
      have hsum : ∀ (m : ℕ) (hm : m ≤ V.card),
          ∑ t : Fin m, (treeProd V A₂ (mix t.val) αs - treeProd V A₂ (mix (t.val + 1)) αs) =
            treeProd V A₂ (mix 0) αs - treeProd V A₂ (mix m) αs := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ r ihr =>
          intro hrle
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihr (Nat.le_of_succ_le hrle)]
          ring
      rw [hsum V.card le_rfl]
      have hm0 : mix 0 = B₁ := by funext s; simp [mix]
      have hmV : mix V.card = B₂ := by funext s; simp [mix, s.isLt]
      rw [hm0, hmV]
    rw [htele]
    refine (supSliceL1_finset_sum_le hJ₀ Finset.univ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : 0 < gapLen V t
    · rw [if_pos ht]
      let Bdiff (s : Fin V.card) : (Fin (gapLen V s) → Fin J₀) → ℂ :=
        if hs : s = t then
          cast (by subst hs; rfl) (fun γ => B₁ t γ - B₂ t γ)
        else mix t.val s
      have hterm_eq : (fun αs => treeProd V A₂ (mix t.val) αs - treeProd V A₂ (mix (t.val + 1)) αs) =
          treeProd V A₂ Bdiff := by
        funext αs
        unfold treeProd
        rw [← mul_sub]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        have hrest1 : (∏ s ∈ Finset.univ.erase t,
            if hpos : 0 < gapLen V s then
              normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
              mix (t.val + 1) s (gapSubword V αs s)
            else 1) =
            ∏ s ∈ Finset.univ.erase t,
              if hpos : 0 < gapLen V s then
                normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
                mix t.val s (gapSubword V αs s)
              else 1 := by
          refine Finset.prod_congr rfl fun s hs => ?_
          have hne : s.val ≠ t.val := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
          have hiff : s.val < t.val + 1 ↔ s.val < t.val := by omega
          simp only [mix, hiff]
        have hrest2 : (∏ s ∈ Finset.univ.erase t,
            if hpos : 0 < gapLen V s then
              normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
              Bdiff s (gapSubword V αs s)
            else 1) =
            ∏ s ∈ Finset.univ.erase t,
              if hpos : 0 < gapLen V s then
                normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
                mix t.val s (gapSubword V αs s)
              else 1 := by
          refine Finset.prod_congr rfl fun s hs => ?_
          simp only [Bdiff, dif_neg (Finset.ne_of_mem_erase hs)]
        rw [hrest1, hrest2, ← sub_mul, dif_pos ht, dif_pos ht, dif_pos ht]
        congr 1
        simp only [mix, Bdiff, dif_pos rfl, lt_irrefl, ↓reduceIte, Nat.lt_succ_self, cast_eq]
        ring
      rw [hterm_eq]
      refine (supSliceL1_treeProd_le hJ₀ V h0 A₂ Bdiff).trans ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), if_pos ht]
      have hBdiff_t : supSliceL1 hJ₀ (Bdiff t) = supSliceL1 hJ₀ (fun γ => B₁ t γ - B₂ t γ) := by
        simp [Bdiff]
      rw [hBdiff_t]
      have hprod_rest : (∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then supSliceL1 hJ₀ (Bdiff s) else 1) ≤
          ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then MB s else 1 := by
        refine Finset.prod_le_prod (fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one)
          fun s hs => ?_
        split_ifs with hpos
        · simp only [Bdiff, dif_neg (Finset.ne_of_mem_erase hs), mix]
          split_ifs
          · exact hMB2 s hpos
          · exact hMB1 s hpos
        · exact le_rfl
      have hMA_nn : 0 ≤ MA := (supSliceL1_nonneg hJ₀ A₂).trans hMA
      calc supSliceL1 hJ₀ A₂ * (supSliceL1 hJ₀ (fun γ => B₁ t γ - B₂ t γ) * _)
          ≤ MA * (supSliceL1 hJ₀ (fun γ => B₁ t γ - B₂ t γ) * _) :=
            mul_le_mul_of_nonneg_right hMA (mul_nonneg (supSliceL1_nonneg hJ₀ _)
              (Finset.prod_nonneg fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one))
        _ ≤ MA * (supSliceL1 hJ₀ (fun γ => B₁ t γ - B₂ t γ) *
              ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then MB s else 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_rest (supSliceL1_nonneg hJ₀ _)) hMA_nn
    · rw [if_neg ht, mul_zero]
      have hzero : (fun αs => treeProd V A₂ (mix t.val) αs - treeProd V A₂ (mix (t.val + 1)) αs) = 0 := by
        funext αs; simp only [Pi.zero_apply, sub_eq_zero]; unfold treeProd; congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        by_cases hst : s = t
        · subst hst; simp [ht]
        · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
          have hiff : s.val < t.val + 1 ↔ s.val < t.val := by omega
          simp only [mix, hiff]
      rw [hzero, supSliceL1_le_iff]
      intro α₀; simp [sliceL1]

/-- Exact sum of `cactusArrayVal` over all `T : RootedCactus k` equals `normMomentArray` for `k ≥ 1`. -/
theorem sum_cactusArrayVal_eq_normMomentArray (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    ∀ (k : ℕ), 0 < k → ∀ (αs : Fin k → Fin J₀),
      (∑ T : RootedCactus k, cactusArrayVal J₀ m T αs) = normMomentArray J₀ m k αs := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk αs
    cases k with
    | zero => omega
    | succ k' =>
      rw [← (rootedCactusNodeEquiv k').symm.sum_comp, Fintype.sum_sigma]
      have houter : ∀ V : {V : Finset (Fin (k' + 1)) // (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V},
          (∑ ch : (∀ s : Fin V.1.card, RootedCactus (gapLen V.1 s)),
            cactusArrayVal J₀ m (.node V.1 V.2 ch) αs) =
          (J₀ : ℂ) ^ k' *
            (coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 αs) *
              ∏ s : Fin V.1.card, outerGapFactor J₀ m (Nat.succ_pos k') V.1 αs s) := by
        intro ⟨V, h0⟩
        simp only [cactusArrayVal]
        rw [← Finset.mul_sum]
        have hF : (∑ ch : (∀ s : Fin V.card, RootedCactus (gapLen V s)),
              ∏ s : Fin V.card,
                if hpos : 0 < gapLen V s then
                  normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                  cactusArrayVal J₀ m (ch s) (gapSubword V αs s)
                else 1) =
            ∏ s : Fin V.card, ∑ T : RootedCactus (gapLen V s),
              if hpos : 0 < gapLen V s then
                normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                cactusArrayVal J₀ m T (gapSubword V αs s)
              else 1 :=
          (Fintype.prod_sum (fun (s : Fin V.card) (T : RootedCactus (gapLen V s)) =>
            if hpos : 0 < gapLen V s then
              normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
              cactusArrayVal J₀ m T (gapSubword V αs s)
            else 1)).symm
        rw [hF]
        have hprod_eq : (∏ s : Fin V.card, ∑ T : RootedCactus (gapLen V s),
              if hpos : 0 < gapLen V s then
                normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                cactusArrayVal J₀ m T (gapSubword V αs s)
              else 1) =
            (J₀ : ℂ) ^ (∑ s : Fin V.card, gapLen V s) *
              ∏ s : Fin V.card, outerGapFactor J₀ m (Nat.succ_pos k') V αs s := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          by_cases hpos : 0 < gapLen V s
          · simp only [dif_pos hpos, ← Finset.mul_sum, ih (gapLen V s) (gapLen_lt V s) hpos]
            unfold outerGapFactor normEqFactor normMomentArray coarseCondMoment
            rw [dif_pos hpos]
            split_ifs
            · ring
            · ring
          · have hg0 : gapLen V s = 0 := Nat.eq_zero_of_not_pos hpos
            have hunique : (Finset.univ : Finset (RootedCactus (gapLen V s))).card = 1 := by
              rw [Finset.card_eq_one]
              refine ⟨cast (by rw [hg0]) RootedCactus.empty, ?_⟩
              ext T; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              generalize hT : gapLen V s = g at T hg0
              subst hg0; cases T; rfl
            have hzero : ∀ T : RootedCactus (gapLen V s),
                (if hpos : 0 < gapLen V s then
                  normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                  cactusArrayVal J₀ m T (gapSubword V αs s)
                else 1) = 1 := fun _ => dif_neg hpos
            simp_rw [hzero]
            rw [Finset.sum_const, hunique, one_smul]
            simp [outerGapFactor, hg0]
        rw [hprod_eq]
        unfold normCumulantArray
        have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k' := by
          have := card_add_sum_gapLen V h0; omega
        rw [← mul_assoc, mul_right_comm ((J₀ : ℂ) ^ (V.card - 1)), mul_assoc, ← pow_add, hpow_sum]
      simp_rw [rootedCactusNodeEquiv, Equiv.coe_fn_symm_mk, houter]
      rw [← Finset.mul_sum]
      -- Split `V = Finset.univ` vs `V ≠ Finset.univ` and use `coarseCondMoment_eq_outerBlock_sum`!
      let S_all : Finset (Finset (Fin (k' + 1))) :=
        Finset.univ.filter fun V => (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V
      let S_prop : Finset (Finset (Fin (k' + 1))) :=
        Finset.univ.filter fun V => (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V ∧ V ≠ Finset.univ
      have hsum_sub : (∑ V : {V : Finset (Fin (k' + 1)) // (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V},
          coarseCumulant J₀ m V.1.card (outerBlockLabels V.1 αs) *
            ∏ s : Fin V.1.card, outerGapFactor J₀ m (Nat.succ_pos k') V.1 αs s) =
          ∑ V ∈ S_all,
            coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
              ∏ s : Fin V.card, outerGapFactor J₀ m (Nat.succ_pos k') V αs s := by
        refine Finset.sum_bij (fun V _ => V.1) (fun V _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩)
          (fun a _ b _ hab => Subtype.ext hab)
          (fun V hV => ⟨⟨V, (Finset.mem_filter.mp hV).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_sub]
      have huniv_mem : Finset.univ ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have herase_eq : S_all.erase Finset.univ = S_prop := by
        ext V; simp [S_all, S_prop, and_comm]
      rw [← Finset.add_sum_erase S_all _ huniv_mem, herase_eq]
      have huniv_term : coarseCumulant J₀ m (Finset.univ : Finset (Fin (k' + 1))).card
            (outerBlockLabels (Finset.univ : Finset (Fin (k' + 1))) αs) *
            (∏ s : Fin (Finset.univ : Finset (Fin (k' + 1))).card,
              outerGapFactor J₀ m (Nat.succ_pos k') Finset.univ αs s) =
          coarseCumulant J₀ m (k' + 1) αs := by
        have hprod1 : (∏ s : Fin (Finset.univ : Finset (Fin (k' + 1))).card,
            outerGapFactor J₀ m (Nat.succ_pos k') Finset.univ αs s) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [outerGapFactor, gapLen_univ s]
        rw [hprod1, mul_one]
        have hcard : (Finset.univ : Finset (Fin (k' + 1))).card = k' + 1 := by simp
        have hcast : ∀ (n : ℕ) (hn : n = k' + 1) (β : Fin n → Fin J₀),
            (∀ i : Fin n, β i = αs (i.cast hn)) → coarseCumulant J₀ m n β = coarseCumulant J₀ m (k' + 1) αs := by
          intro n hn β hβ; subst hn; congr 1; funext i; exact hβ i
        exact hcast _ hcard _ fun i => by unfold outerBlockLabels; congr 1; exact Fin.ext (outerIdx_univ i)
      rw [huniv_term, ← coarseCondMoment_eq_outerBlock_sum]
      unfold normMomentArray coarseCondMoment
      rw [pow_succ', mul_assoc]; ring

/-! #### 1D Cell Conditional Expectation and Exact Covariance Identity -/

/-- Conditional probability average `E_{qLaw}[f | X ∈ I_α] = J₀ ∫ 1_{I_α}(x) f(x) dqLaw(x)`. -/
def cellProbAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (f : ℝ → ℝ) : ℝ :=
  (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ α x * f x ∂(qLaw hl : Measure ℝ)

theorem cellProbAvg_const {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (c : ℝ) :
    cellProbAvg hl hJ₀ α (fun _ => c) = c := by
  unfold cellProbAvg
  simp_rw [mul_comm (coarseCellInd hl hJ₀ α _) c]
  rw [integral_const_mul, integral_coarseCellInd hl hJ₀ α, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hJ₀).ne', mul_one]

theorem cellProbAvg_abs_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf_m : AEStronglyMeasurable f (qLaw hl : Measure ℝ))
    (hf_bd : ∀ x ∈ coarseCellSet hl hJ₀ α, |f x| ≤ M) :
    |cellProbAvg hl hJ₀ α f| ≤ M := by
  unfold cellProbAvg
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  rw [abs_mul, abs_of_pos hJ₀pos]
  have hint_le : |∫ x, coarseCellInd hl hJ₀ α x * f x ∂(qLaw hl : Measure ℝ)| ≤
      M * ∫ x, coarseCellInd hl hJ₀ α x ∂(qLaw hl : Measure ℝ) := by
    rw [← integral_const_mul]
    calc |∫ x, coarseCellInd hl hJ₀ α x * f x ∂(qLaw hl : Measure ℝ)|
        ≤ ∫ x, |coarseCellInd hl hJ₀ α x * f x| ∂(qLaw hl : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, M * coarseCellInd hl hJ₀ α x ∂(qLaw hl : Measure ℝ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((integrable_const M).mono' ((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.const_mul M)
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1]
                exact mul_le_of_le_one_right hM (coarseCellInd_bounds hl hJ₀ α x).2))
            (Eventually.of_forall fun x => ?_)
          unfold coarseCellInd Set.indicator
          by_cases hx : x ∈ coarseCellSet hl hJ₀ α
          · simp only [hx, ↓reduceIte, one_mul, mul_one]; exact hf_bd x hx
          · simp [hx]
  calc (J₀ : ℝ) * |∫ x, coarseCellInd hl hJ₀ α x * f x ∂(qLaw hl : Measure ℝ)|
      ≤ (J₀ : ℝ) * (M * (J₀ : ℝ)⁻¹) := by
        rw [← integral_coarseCellInd hl hJ₀ α]
        exact mul_le_mul_of_nonneg_left hint_le hJ₀pos.le
    _ = M := by field_simp [hJ₀pos.ne']

/-- **Exact symmetric 1D cell-covariance identity** for bounded measurable functions `f, g` on `coarseCellSet α`. -/
theorem cellProbAvg_cov_eq {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {f g : ℝ → ℝ} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_m : AEStronglyMeasurable f (qLaw hl : Measure ℝ))
    (hg_m : AEStronglyMeasurable g (qLaw hl : Measure ℝ))
    (hf_bd : ∀ x ∈ coarseCellSet hl hJ₀ α, |f x| ≤ Mf)
    (hg_bd : ∀ x ∈ coarseCellSet hl hJ₀ α, |g x| ≤ Mg) :
    cellProbAvg hl hJ₀ α (fun x => f x * g x) - cellProbAvg hl hJ₀ α f * cellProbAvg hl hJ₀ α g =
      (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
        ∫ x, (∫ y, coarseCellInd hl hJ₀ α x * coarseCellInd hl hJ₀ α y * (f x - f y) * (g x - g y)
          ∂(qLaw hl : Measure ℝ)) ∂(qLaw hl : Measure ℝ) := by
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let ind := coarseCellInd hl hJ₀ α
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hind_int : Integrable ind μ :=
    (integrable_const (1 : ℝ)).mono' (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1]
        exact (coarseCellInd_bounds hl hJ₀ α x).2)
  have hif_int : Integrable (fun x => ind x * f x) μ :=
    (integrable_const Mf).mono' ((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.mul hf_m)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
        by_cases hx : x ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, ↓reduceIte, one_mul]; exact hf_bd x hx
        · simp [hx, hMf])
  have hig_int : Integrable (fun x => ind x * g x) μ :=
    (integrable_const Mg).mono' ((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.mul hg_m)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
        by_cases hx : x ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, ↓reduceIte, one_mul]; exact hg_bd x hx
        · simp [hx, hMg])
  have hifg_int : Integrable (fun x => ind x * (f x * g x)) μ :=
    (integrable_const (Mf * Mg)).mono' ((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.mul (hf_m.mul hg_m))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
        by_cases hx : x ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, ↓reduceIte, one_mul, abs_mul]
          exact mul_le_mul (hf_bd x hx) (hg_bd x hx) (abs_nonneg _) hMf
        · simp [hx, mul_nonneg hMf hMg])
  have hinner : ∀ x : ℝ,
      (∫ y, ind x * ind y * (f x - f y) * (g x - g y) ∂μ) =
      (ind x * (f x * g x)) * (∫ y, ind y ∂μ) -
      (ind x * f x) * (∫ y, ind y * g y ∂μ) -
      (ind x * g x) * (∫ y, ind y * f y ∂μ) +
      ind x * (∫ y, ind y * (f y * g y) ∂μ) := by
    intro x
    let t1 : ℝ → ℝ := fun y => (ind x * (f x * g x)) * ind y
    let t2 : ℝ → ℝ := fun y => (ind x * f x) * (ind y * g y)
    let t3 : ℝ → ℝ := fun y => (ind x * g x) * (ind y * f y)
    let t4 : ℝ → ℝ := fun y => ind x * (ind y * (f y * g y))
    have ht1 : Integrable t1 μ := hind_int.const_mul _
    have ht2 : Integrable t2 μ := hig_int.const_mul _
    have ht3 : Integrable t3 μ := hif_int.const_mul _
    have ht4 : Integrable t4 μ := hifg_int.const_mul _
    have ht12 : Integrable (fun y => t1 y - t2 y) μ := ht1.sub ht2
    have ht123 : Integrable (fun y => t1 y - t2 y - t3 y) μ := ht12.sub ht3
    have hexp : (fun y => ind x * ind y * (f x - f y) * (g x - g y)) =
        fun y => ((t1 y - t2 y) - t3 y) + t4 y := by
      funext y; dsimp only [t1, t2, t3, t4]; ring
    rw [hexp, integral_add ht123 ht4, integral_sub ht12 ht3, integral_sub ht1 ht2]
    simp only [t1, t2, t3, t4, integral_const_mul]
  change _ = (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
    ∫ x, (∫ y, ind x * ind y * (f x - f y) * (g x - g y) ∂μ) ∂μ
  simp_rw [hinner]
  let u1 : ℝ → ℝ := fun x => (ind x * (f x * g x)) * (∫ y, ind y ∂μ)
  let u2 : ℝ → ℝ := fun x => (ind x * f x) * (∫ y, ind y * g y ∂μ)
  let u3 : ℝ → ℝ := fun x => (ind x * g x) * (∫ y, ind y * f y ∂μ)
  let u4 : ℝ → ℝ := fun x => ind x * (∫ y, ind y * (f y * g y) ∂μ)
  have hu1 : Integrable u1 μ := hifg_int.mul_const _
  have hu2 : Integrable u2 μ := hif_int.mul_const _
  have hu3 : Integrable u3 μ := hig_int.mul_const _
  have hu4 : Integrable u4 μ := hind_int.mul_const _
  have hu12 : Integrable (fun x => u1 x - u2 x) μ := hu1.sub hu2
  have hu123 : Integrable (fun x => u1 x - u2 x - u3 x) μ := hu12.sub hu3
  have houter_eq : (fun x => (ind x * (f x * g x)) * (∫ y, ind y ∂μ) - (ind x * f x) * (∫ y, ind y * g y ∂μ) -
      (ind x * g x) * (∫ y, ind y * f y ∂μ) + ind x * (∫ y, ind y * (f y * g y) ∂μ)) =
      fun x => ((u1 x - u2 x) - u3 x) + u4 x := rfl
  rw [houter_eq, integral_add hu123 hu4, integral_sub hu12 hu3, integral_sub hu1 hu2]
  simp only [u1, u2, u3, u4, integral_mul_const]
  have hmass : ∫ y, ind y ∂μ = (J₀ : ℝ)⁻¹ := integral_coarseCellInd hl hJ₀ α
  rw [hmass]
  unfold cellProbAvg
  change (J₀ : ℝ) * ∫ x, ind x * (f x * g x) ∂μ - ((J₀ : ℝ) * ∫ x, ind x * f x ∂μ) * ((J₀ : ℝ) * ∫ x, ind x * g x ∂μ) = _
  field_simp [hJ₀pos.ne']
  ring

/-- **Summed 1D cell-covariance bound:** pulls `∑ γ ∈ S` inside the symmetric double integral so
only the summed Lipschitz constant `L_sum` of `g_γ` is needed! -/
theorem sum_cellProbAvg_cov_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {ι : Type*} (S : Finset ι) (f : ℝ → ℝ) (gs : ι → ℝ → ℝ)
    {Mf Mg Lf Lsum : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hLf : 0 ≤ Lf) (hLsum : 0 ≤ Lsum)
    (hf_m : AEStronglyMeasurable f (qLaw hl : Measure ℝ))
    (hgs_m : ∀ γ ∈ S, AEStronglyMeasurable (gs γ) (qLaw hl : Measure ℝ))
    (hf_bd : ∀ x ∈ coarseCellSet hl hJ₀ α, |f x| ≤ Mf)
    (hgs_bd : ∀ γ ∈ S, ∀ x ∈ coarseCellSet hl hJ₀ α, |gs γ x| ≤ Mg)
    (hf_lip : ∀ x ∈ coarseCellSet hl hJ₀ α, ∀ y ∈ coarseCellSet hl hJ₀ α, |f x - f y| ≤ Lf * |x - y|)
    (hgs_lip : ∀ x ∈ coarseCellSet hl hJ₀ α, ∀ y ∈ coarseCellSet hl hJ₀ α,
      ∑ γ ∈ S, |gs γ x - gs γ y| ≤ Lsum * |x - y|) :
    ∑ γ ∈ S, |cellProbAvg hl hJ₀ α (fun x => f x * gs γ x) -
        cellProbAvg hl hJ₀ α f * cellProbAvg hl hJ₀ α (gs γ)| ≤
      (1 / 2 : ℝ) * Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 := by
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let ind := coarseCellInd hl hJ₀ α
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hd₀_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
  have hdiam_xy : ∀ x ∈ coarseCellSet hl hJ₀ α, ∀ y ∈ coarseCellSet hl hJ₀ α, |x - y| ≤ coarseMeshDiam hl hJ₀ := by
    intro x hx y hy
    have hw : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt - coarseEndpoint hl hJ₀ α.val α.isLt.le ≤
        coarseMeshDiam hl hJ₀ := by
      rw [← width_eq_coarseEndpoint_sub hl hJ₀ α]
      exact width_le_coarseMeshDiam hl hJ₀ α
    rw [abs_le]
    exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2, hw], by linarith [hx.1, hx.2, hy.1, hy.2, hw]⟩
  have hterm : ∀ γ ∈ S,
      |cellProbAvg hl hJ₀ α (fun x => f x * gs γ x) -
        cellProbAvg hl hJ₀ α f * cellProbAvg hl hJ₀ α (gs γ)| ≤
      (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
        ∫ x, (∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) ∂μ := by
    intro γ hγ
    rw [cellProbAvg_cov_eq hl hJ₀ α hMf hMg hf_m (hgs_m γ hγ) hf_bd (hgs_bd γ hγ),
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinner_le : ∀ x : ℝ,
        |∫ y, ind x * ind y * (f x - f y) * (gs γ x - gs γ y) ∂μ| ≤
          ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ := by
      intro x
      calc |∫ y, ind x * ind y * (f x - f y) * (gs γ x - gs γ y) ∂μ|
          ≤ ∫ y, |ind x * ind y * (f x - f y) * (gs γ x - gs γ y)| ∂μ :=
            abs_integral_le_integral_abs
        _ = ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [mul_assoc (ind x * ind y), abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1,
              abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α y).1]
    have hbd_int : ∀ x : ℝ, Integrable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ := by
      intro x
      have haesm : AEStronglyMeasurable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ :=
        (((aestronglyMeasurable_const.mul (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable)).mul
          ((aestronglyMeasurable_const.sub hf_m).norm.mul (aestronglyMeasurable_const.sub (hgs_m γ hγ)).norm))
      refine (integrable_const ((2 * Mf) * (2 * Mg))).mono' haesm (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
      by_cases hx : x ∈ coarseCellSet hl hJ₀ α
      · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, hy, ↓reduceIte, one_mul, abs_mul, abs_abs]
          have h1 : |f x - f y| ≤ 2 * Mf := (abs_sub _ _).trans (by linarith [hf_bd x hx, hf_bd y hy])
          have h2 : |gs γ x - gs γ y| ≤ 2 * Mg := (abs_sub _ _).trans (by linarith [hgs_bd γ hγ x hx, hgs_bd γ hγ y hy])
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        · simp [hy]; positivity
      · simp [hx]; positivity
    have houter_int : Integrable (fun x => ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) μ := by
      have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ind p.1 * ind p.2 * (|f p.1 - f p.2| * |gs γ p.1 - gs γ p.2|)) (μ.prod μ) := by
        have h1 := (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
        have h2 := (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
        have hf1 := hf_m.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
        have hf2 := hf_m.comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
        have hg1 := (hgs_m γ hγ).comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
        have hg2 := (hgs_m γ hγ).comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
        exact (h1.mul h2).mul ((hf1.sub hf2).norm.mul (hg1.sub hg2).norm)
      refine (integrable_const ((2 * Mf) * (2 * Mg))).mono' hprod_m.integral_prod_right' (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y =>
        mul_nonneg (mul_nonneg (coarseCellInd_bounds hl hJ₀ α x).1 (coarseCellInd_bounds hl hJ₀ α y).1)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
      calc ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ
          ≤ ∫ _y, (2 * Mf) * (2 * Mg) ∂μ := by
            refine integral_mono (hbd_int x) (integrable_const _) fun y => ?_
            unfold ind coarseCellInd Set.indicator
            by_cases hx : x ∈ coarseCellSet hl hJ₀ α
            · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
              · simp only [hx, hy, ↓reduceIte, one_mul]
                exact mul_le_mul ((abs_sub _ _).trans (by linarith [hf_bd x hx, hf_bd y hy]))
                  ((abs_sub _ _).trans (by linarith [hgs_bd γ hγ x hx, hgs_bd γ hγ y hy]))
                  (abs_nonneg _) (by positivity)
              · simp [hy]; positivity
            · simp [hx]; positivity
        _ = (2 * Mf) * (2 * Mg) := by simp
    exact abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) houter_int
        (Eventually.of_forall hinner_le))
  -- Now pull `∑ γ ∈ S` inside BOTH integrals and apply `hf_lip`, `hgs_lip`, and `hdiam_xy`!
  have hdom : ∀ x : ℝ,
      (∑ γ ∈ S, ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) ≤
        (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2) * (ind x * (J₀ : ℝ)⁻¹) := by
    intro x
    have hbd_int : ∀ γ ∈ S, Integrable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ := by
      intro γ hγ
      have haesm : AEStronglyMeasurable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ :=
        (((aestronglyMeasurable_const.mul (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable)).mul
          ((aestronglyMeasurable_const.sub hf_m).norm.mul (aestronglyMeasurable_const.sub (hgs_m γ hγ)).norm))
      refine (integrable_const ((2 * Mf) * (2 * Mg))).mono' haesm (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
      by_cases hx : x ∈ coarseCellSet hl hJ₀ α
      · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, hy, ↓reduceIte, one_mul, abs_mul, abs_abs]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith [hf_bd x hx, hf_bd y hy]))
            ((abs_sub _ _).trans (by linarith [hgs_bd γ hγ x hx, hgs_bd γ hγ y hy]))
            (abs_nonneg _) (by positivity)
        · simp [hy]; positivity
      · simp [hx]; positivity
    rw [← integral_finset_sum S hbd_int]
    have hupper_int : Integrable (fun y => (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2) * (ind x * ind y)) μ :=
      (integrable_const (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2)).mono'
        (((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.const_mul (ind x)).const_mul _)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2), abs_mul,
            abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1,
            abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α y).1]
          exact mul_le_of_le_one_right (by positivity)
            (mul_le_one₀ (coarseCellInd_bounds hl hJ₀ α x).2 (coarseCellInd_bounds hl hJ₀ α y).1
              (coarseCellInd_bounds hl hJ₀ α y).2))
    calc ∫ y, ∑ γ ∈ S, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ
        ≤ ∫ y, (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2) * (ind x * ind y) ∂μ := by
          refine integral_mono (integrable_finset_sum S hbd_int) hupper_int fun y => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          unfold ind coarseCellInd Set.indicator
          by_cases hx : x ∈ coarseCellSet hl hJ₀ α
          · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
            · simp only [hx, hy, ↓reduceIte, one_mul, mul_one]
              have hxy := hdiam_xy x hx y hy
              calc |f x - f y| * ∑ γ ∈ S, |gs γ x - gs γ y|
                  ≤ (Lf * |x - y|) * (Lsum * |x - y|) :=
                    mul_le_mul (hf_lip x hx y hy) (hgs_lip x hx y hy)
                      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hLf (abs_nonneg _))
                _ = Lf * Lsum * |x - y| ^ 2 := by ring
                _ ≤ Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxy 2) (mul_nonneg hLf hLsum)
            · simp [hy]
          · simp [hx]
      _ = (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2) * (ind x * (J₀ : ℝ)⁻¹) := by
          rw [integral_const_mul, integral_const_mul, integral_coarseCellInd hl hJ₀ α]
  have houter_int_each : ∀ γ ∈ S, Integrable (fun x => ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) μ := by
    intro γ hγ
    have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ind p.1 * ind p.2 * (|f p.1 - f p.2| * |gs γ p.1 - gs γ p.2|)) (μ.prod μ) := by
      have h1 := (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
      have h2 := (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
      have hf1 := hf_m.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
      have hf2 := hf_m.comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
      have hg1 := (hgs_m γ hγ).comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
      have hg2 := (hgs_m γ hγ).comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ))
      exact (h1.mul h2).mul ((hf1.sub hf2).norm.mul (hg1.sub hg2).norm)
    refine (integrable_const ((2 * Mf) * (2 * Mg))).mono' hprod_m.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (coarseCellInd_bounds hl hJ₀ α x).1 (coarseCellInd_bounds hl hJ₀ α y).1)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
    have hbd_int : Integrable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ := by
      have haesm : AEStronglyMeasurable (fun y => ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|)) μ :=
        (((aestronglyMeasurable_const.mul (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable)).mul
          ((aestronglyMeasurable_const.sub hf_m).norm.mul (aestronglyMeasurable_const.sub (hgs_m γ hγ)).norm))
      refine (integrable_const ((2 * Mf) * (2 * Mg))).mono' haesm (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]; unfold ind coarseCellInd Set.indicator
      by_cases hx : x ∈ coarseCellSet hl hJ₀ α
      · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
        · simp only [hx, hy, ↓reduceIte, one_mul, abs_mul, abs_abs]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith [hf_bd x hx, hf_bd y hy]))
            ((abs_sub _ _).trans (by linarith [hgs_bd γ hγ x hx, hgs_bd γ hγ y hy]))
            (abs_nonneg _) (by positivity)
        · simp [hy]; positivity
      · simp [hx]; positivity
    calc ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ
        ≤ ∫ _y, (2 * Mf) * (2 * Mg) ∂μ := by
          refine integral_mono hbd_int (integrable_const _) fun y => ?_
          unfold ind coarseCellInd Set.indicator
          by_cases hx : x ∈ coarseCellSet hl hJ₀ α
          · by_cases hy : y ∈ coarseCellSet hl hJ₀ α
            · simp only [hx, hy, ↓reduceIte, one_mul]
              exact mul_le_mul ((abs_sub _ _).trans (by linarith [hf_bd x hx, hf_bd y hy]))
                ((abs_sub _ _).trans (by linarith [hgs_bd γ hγ x hx, hgs_bd γ hγ y hy]))
                (abs_nonneg _) (by positivity)
            · simp [hy]; positivity
          · simp [hx]; positivity
      _ = (2 * Mf) * (2 * Mg) := by simp
  calc ∑ γ ∈ S, |cellProbAvg hl hJ₀ α (fun x => f x * gs γ x) -
          cellProbAvg hl hJ₀ α f * cellProbAvg hl hJ₀ α (gs γ)|
      ≤ ∑ γ ∈ S, ((1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
          ∫ x, (∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) ∂μ) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
          ∫ x, (∑ γ ∈ S, ∫ y, ind x * ind y * (|f x - f y| * |gs γ x - gs γ y|) ∂μ) ∂μ := by
        rw [← Finset.mul_sum, integral_finset_sum S houter_int_each]
    _ ≤ (1 / 2 : ℝ) * (J₀ : ℝ) ^ 2 *
          ∫ x, ((Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2) * (ind x * (J₀ : ℝ)⁻¹)) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finset_sum S houter_int_each) ?_ hdom) (by positivity)
        exact (integrable_const (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 * (J₀ : ℝ)⁻¹)).mono'
          (((coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable.mul_const _).const_mul _)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2), abs_mul,
              abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1, abs_of_nonneg (by positivity : 0 ≤ (J₀ : ℝ)⁻¹)]
            have h1 := (coarseCellInd_bounds hl hJ₀ α x).2
            have hC : 0 ≤ Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 * (J₀ : ℝ)⁻¹ := by positivity
            calc Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 * (coarseCellInd hl hJ₀ α x * (J₀ : ℝ)⁻¹)
                = (Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 * (J₀ : ℝ)⁻¹) * coarseCellInd hl hJ₀ α x := by ring
              _ ≤ Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 * (J₀ : ℝ)⁻¹ := mul_le_of_le_one_right hC h1)
    _ = (1 / 2 : ℝ) * Lf * Lsum * (coarseMeshDiam hl hJ₀) ^ 2 := by
        rw [integral_const_mul, integral_mul_const, integral_coarseCellInd hl hJ₀ α]
        field_simp [hJ₀pos.ne']

/-! #### Smooth Conditional Cactus Function (Root-0 Indicator Factored Out) -/

/-- Normalized smooth conditional cactus function `H̃_T(γ, x₀)` (`J₀^{k - 1}` times `nativeCactusCondFn`
with the root-0 cell indicator `coarseCellInd (γ 0) x₀` factored out, and all gap-equality indicators
explicitly separated out!). -/
def nativeCactusSmoothFn {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    {k : ℕ} → RootedCactus k → (Fin k → Fin J₀) → ℝ → ℝ
  | 0, RootedCactus.empty, _, _ => 1
  | k + 1, RootedCactus.node V _ children, γ, x₀ =>
      let μ : Measure ℝ := (qLaw hl : Measure ℝ)
      (∏ s : Fin V.card,
        if hpos : 0 < gapLen V s then
          if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k) V s) then (J₀ : ℝ) else 0
        else 1) *
      ((J₀ : ℝ) ^ (V.card - 1) *
        ∫ ys : Fin (V.card - 1) → ℝ,
          let xs : Fin V.card → ℝ :=
            fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
          nativeQCumulantDensity hl xs *
            (∏ s : Fin V.card,
              (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s)) *
              (if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
              else 1))
        ∂(Measure.pi fun _ : Fin (V.card - 1) => μ))

/-- Exact factorization: for every `k ≥ 1`, `T : RootedCactus k`, `γ : Fin k → Fin J₀`, and `x₀ : ℝ`,
`J₀^{k - 1} * nativeCactusCondFn hl (nativeQCumulantDensity hl) T (coarseCellInd hl hJ₀ ∘ γ) x₀ =
  coarseCellInd hl hJ₀ (γ 0) x₀ * nativeCactusSmoothFn hl hJ₀ T γ x₀`! -/
theorem nativeCactusCondFn_eq_ind_mul_smooth {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ {k : ℕ} (hk : 0 < k) (T : RootedCactus k) (γ : Fin k → Fin J₀) (x₀ : ℝ),
      (J₀ : ℝ) ^ (k - 1) *
        nativeCactusCondFn hl (nativeQCumulantDensity hl) T (fun i x => coarseCellInd hl hJ₀ (γ i) x) x₀ =
        coarseCellInd hl hJ₀ (γ ⟨0, hk⟩) x₀ * nativeCactusSmoothFn hl hJ₀ T γ x₀
  | 0, hk, _, _, _ => by omega
  | k + 1, _, RootedCactus.node V h0 children, γ, x₀ => by
    have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
    have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k := by
      have := card_add_sum_gapLen V h0; omega
    have hpow_split : (J₀ : ℝ) ^ k = (J₀ : ℝ) ^ (V.card - 1) *
        (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) else 1) *
        (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) ^ (gapLen V s - 1) else 1) := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : (∏ s : Fin V.card,
          (if 0 < gapLen V s then (J₀ : ℝ) else 1) *
          (if 0 < gapLen V s then (J₀ : ℝ) ^ (gapLen V s - 1) else 1)) =
          (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun s _ => ?_
        split_ifs with hpos
        · rw [← pow_succ', Nat.sub_add_cancel hpos]
        · have hg0 : gapLen V s = 0 := Nat.eq_zero_of_not_pos hpos
          rw [hg0, pow_zero, mul_one]
      rw [h1, ← pow_add, hpow_sum]
    -- Rewrite the RHS `nativeCactusSmoothFn` and pull all constants into the `ys`-integral!
    simp only [nativeCactusCondFn, nativeCactusSmoothFn, Nat.add_sub_cancel]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
    let xs : Fin V.card → ℝ :=
      fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
    dsimp only
    -- Check the product over `s : Fin V.card` via cyclic shift `finCycPrev`!
    have hslot : ∀ s : Fin V.card,
        ((if hpos : 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1) *
          (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s))
              (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) (finCycPrev s)) (xs s))) =
        (if hpos : 0 < gapLen V (finCycPrev s) then
            if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)) then 1 else 0
          else 1) *
        (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
          (if 0 < gapLen V (finCycPrev s) then
            nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
          else 1)) := by
      intro s
      let t := finCycPrev s
      by_cases hpos : 0 < gapLen V t
      · rw [dif_pos hpos, dif_pos hpos, if_pos hpos]
        have hgap_eq : gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) t =
            fun u x => coarseCellInd hl hJ₀ (gapSubword V γ t u) x := rfl
        have hih := nativeCactusCondFn_eq_ind_mul_smooth hl hJ₀ hpos (children t) (gapSubword V γ t) (xs s)
        have hgap_mul : (J₀ : ℝ) ^ (gapLen V t - 1) *
            (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
              nativeCactusCondFn hl (nativeQCumulantDensity hl) (children t)
                (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) t) (xs s)) =
            (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
              coarseCellInd hl hJ₀ (gapSubword V γ t ⟨0, hpos⟩) (xs s)) *
              nativeCactusSmoothFn hl hJ₀ (children t) (gapSubword V γ t) (xs s) := by
          rw [hgap_eq, mul_left_comm, hih]; ring
        rw [hgap_mul, gapSubword_zero V γ t hpos, coarseCellInd_mul_eq_ite hl hJ₀]
        have hright : gapRightIdx (Nat.succ_pos k) V t = outerIdx V s := by
          rw [gapRightIdx_eq_outerIdx_finCycNext V h0 t, finCycNext_finCycPrev s]
        rw [hright]
        by_cases heq : γ (gapLeftIdx V t hpos) = γ (outerIdx V s)
        · rw [if_pos heq.symm, if_pos heq, one_mul]
        · rw [if_neg (Ne.symm heq), if_neg heq]; ring
      · have hg0 : gapLen V t = 0 := Nat.eq_zero_of_not_pos hpos
        rw [dif_neg hpos, dif_neg hpos, if_neg hpos,
          nativeCactusCondFn_of_zero hl (nativeQCumulantDensity hl) hg0]
    -- Shift the cyclic index `finCycPrev s` to `s` on the `J₀` and indicator products!
    have hshift1 : (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) ^ (gapLen V s - 1) else 1) =
        ∏ s : Fin V.card, if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1 :=
      (Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun _ => rfl).symm
    have hshift2 : (∏ s : Fin V.card,
          if hpos : 0 < gapLen V s then
            if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k) V s) then (J₀ : ℝ) else 0
          else 1) =
        (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) else 1) *
        (∏ s : Fin V.card,
          if hpos : 0 < gapLen V (finCycPrev s) then
            if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)) then 1 else 0
          else 1) := by
      have hcyc : (∏ s : Fin V.card,
            if hpos : 0 < gapLen V (finCycPrev s) then
              if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)) then (1 : ℝ) else 0
            else 1) =
          ∏ s : Fin V.card,
            if hpos : 0 < gapLen V s then
              if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k) V s) then (1 : ℝ) else 0
            else 1 :=
        Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun _ => rfl
      calc (∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k) V s) then (J₀ : ℝ) else 0
              else 1)
          = (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) else 1) *
            (∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k) V s) then 1 else 0
              else 1) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun s _ => by split_ifs <;> ring
        _ = _ := congrArg _ hcyc.symm
    have hind_split : (∏ s : Fin V.card,
          coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
          (if 0 < gapLen V (finCycPrev s) then
            nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
          else 1)) =
        coarseCellInd hl hJ₀ (γ ⟨0, Nat.succ_pos k⟩) x₀ *
        ∏ s : Fin V.card,
          (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s)) *
          (if 0 < gapLen V (finCycPrev s) then
            nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
          else 1) := by
      let s0 : Fin V.card := ⟨0, hr⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
      have hrest : (∏ s ∈ Finset.univ.erase s0,
            coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
            (if 0 < gapLen V (finCycPrev s) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
            else 1)) =
          ∏ s ∈ Finset.univ.erase s0,
            (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s)) *
            (if 0 < gapLen V (finCycPrev s) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
            else 1) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
        rw [if_neg hne]
      rw [hrest]
      have hs0_xs : xs s0 = x₀ := by simp [xs, s0]
      have hs0_out : outerIdx V s0 = ⟨0, Nat.succ_pos k⟩ := outerIdx_zero_eq_zero V h0
      have hs0_val : s0.val = 0 := rfl
      rw [hs0_xs, hs0_out, hs0_val, if_pos rfl, one_mul]
      ring
    rw [hpow_split, hshift1, hshift2]
    have hprod_comb :
        (∏ s : Fin V.card, if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1) *
        (∏ s : Fin V.card, coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
          nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s))
            (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) (finCycPrev s)) (xs s)) =
        (∏ s : Fin V.card,
          if hpos : 0 < gapLen V (finCycPrev s) then
            if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)) then 1 else 0
          else 1) *
        (coarseCellInd hl hJ₀ (γ ⟨0, Nat.succ_pos k⟩) x₀ *
          ∏ s : Fin V.card,
            (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s)) *
            (if 0 < gapLen V (finCycPrev s) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
            else 1)) := by
      rw [← Finset.prod_mul_distrib]
      have hslot' : (∏ s : Fin V.card,
            (if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1) *
            (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
              nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s))
                (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) (finCycPrev s)) (xs s))) =
          ∏ s : Fin V.card,
            (if hpos : 0 < gapLen V (finCycPrev s) then
              if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k) V (finCycPrev s)) then 1 else 0
            else 1) *
            (coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
              (if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xs s)
              else 1)) :=
        Finset.prod_congr rfl fun s _ => hslot s
      rw [hslot', Finset.prod_mul_distrib, hind_split]
    calc ((J₀ : ℝ) ^ (V.card - 1) * (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) else 1) *
            ∏ s : Fin V.card, if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1) *
          (nativeQCumulantDensity hl xs *
            ∏ s : Fin V.card, coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
              nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s))
                (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) (finCycPrev s)) (xs s))
        = (J₀ : ℝ) ^ (V.card - 1) * (∏ s : Fin V.card, if 0 < gapLen V s then (J₀ : ℝ) else 1) *
            nativeQCumulantDensity hl xs *
            ((∏ s : Fin V.card, if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) else 1) *
              ∏ s : Fin V.card, coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xs s) *
                nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s))
                  (gapSubfun V (fun i x => coarseCellInd hl hJ₀ (γ i) x) (finCycPrev s)) (xs s)) := by ring
      _ = _ := by rw [hprod_comb]; ring

/-- Native cell-integrated cactus array `J₀^k * nativeCactusVal T (coarseCellInd ∘ αs)`. -/
def nativeCactusCellArray {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (T : RootedCactus k) (αs : Fin k → Fin J₀) : ℂ :=
  ((J₀ : ℝ) ^ k * nativeCactusVal hl (nativeQCumulantDensity hl) T
    (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℂ)

/-- Native cell-averaged cumulant array `J₀^k * ∫ nativeQCumulantDensity(xs) ∏ 1_{I_{α_i}}(x_i) dμ^k`. -/
def nativeCumulantCellAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (k : ℕ)
    (αs : Fin k → Fin J₀) : ℂ :=
  if k = 0 then 0
  else ((J₀ : ℝ) ^ k * ∫ xs : Fin k → ℝ,
    nativeQCumulantDensity hl xs * ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)
    ∂(Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ)) : ℂ)

theorem sum_nativeCactusCellArray_eq_normMomentArray {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (αs : Fin k → Fin J₀) :
    (∑ T : RootedCactus k, nativeCactusCellArray hl hJ₀ T αs) =
      normMomentArray J₀ (nativeCoarseMoment hl hJ₀) k αs := by
  unfold nativeCactusCellArray normMomentArray
  rw [nativeCoarseMoment_eq_sum_cactus hl hJ₀ αs]
  push_cast
  rw [Finset.mul_sum]

/-- `nativeCactusCellArray` equals `cellProbAvg (αs 0) (nativeCactusSmoothFn T αs)` for `k ≥ 1`. -/
theorem nativeCactusCellArray_eq_cellProbAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : 0 < k) (T : RootedCactus k) (αs : Fin k → Fin J₀) :
    nativeCactusCellArray hl hJ₀ T αs =
      (cellProbAvg hl hJ₀ (αs ⟨0, hk⟩) (nativeCactusSmoothFn hl hJ₀ T αs) : ℂ) := by
  unfold nativeCactusCellArray cellProbAvg nativeCactusVal
  norm_cast
  rw [Nat.cast_pow]
  have hpow : (J₀ : ℝ) ^ k = (J₀ : ℝ) * (J₀ : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hpow, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
  exact nativeCactusCondFn_eq_ind_mul_smooth hl hJ₀ hk T αs x₀

/-- **Uniform `O(1)` slice-sum boundedness, measurability, and Lipschitz regularity of `nativeCactusSmoothFn`**
for every `T : RootedCactus k` (`k ≥ 1`), with constants `M_T, L_T` completely independent of `J₀`! -/
theorem nativeCactusSmoothFn_slice_bounds {lam : ℝ} (hl : 0 < lam) :
    ∀ {k : ℕ} (hk : 0 < k) (T : RootedCactus k),
      ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
        ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
          (∀ γ : Fin k → Fin J₀,
            ContinuousOn (nativeCactusSmoothFn hl hJ₀ T γ) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) ∧
          (∀ γ : Fin k → Fin J₀, ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
            |nativeCactusSmoothFn hl hJ₀ T γ x₀| ≤ (J₀ : ℝ) ^ (k - 1) * M) ∧
          (∀ α : Fin J₀, ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
            ((J₀ : ℝ)⁻¹ ^ (k - 1)) *
              ∑ γ ∈ Finset.univ.filter (fun γ : Fin k → Fin J₀ => γ ⟨0, hk⟩ = α),
                |nativeCactusSmoothFn hl hJ₀ T γ x₀| ≤ M) ∧
          (∀ α : Fin J₀, ∀ x₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
            ∀ y₀ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
            ((J₀ : ℝ)⁻¹ ^ (k - 1)) *
              ∑ γ ∈ Finset.univ.filter (fun γ : Fin k → Fin J₀ => γ ⟨0, hk⟩ = α),
                |nativeCactusSmoothFn hl hJ₀ T γ x₀ - nativeCactusSmoothFn hl hJ₀ T γ y₀| ≤
              L * |x₀ - y₀|) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let cLipConst : ℝ := (1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam
  have hcLip_nn : 0 ≤ cLipConst := by
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    positivity
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk T
    cases T with
    | empty => omega
    | @node k' V h0 children =>
      have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let Mc : ℝ := (nativeQCumulant_chebRep hl V.card).norm
      have hMc_nn : 0 ≤ Mc := (nativeQCumulant_chebRep hl V.card).norm_nonneg (by linarith [chebR_gt_one hl])
      let Lc : ℝ := cLipConst * Mc
      have hLc_nn : 0 ≤ Lc := mul_nonneg hcLip_nn hMc_nn
      -- Extract IH constants `(Mch s, Lch s)` for every gap `s : Fin V.card`
      have hch_ex : ∀ s : Fin V.card, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
          (∀ (hpos : 0 < gapLen V s) {J₀ : ℕ} (hJ₀ : 0 < J₀),
            (∀ γ, ContinuousOn (nativeCactusSmoothFn hl hJ₀ (children s) γ) I) ∧
            (∀ γ, ∀ x₀ ∈ I, |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀| ≤ (J₀ : ℝ) ^ (gapLen V s - 1) * M) ∧
            (∀ α : Fin J₀, ∀ x₀ ∈ I,
              ((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) *
                ∑ γ ∈ Finset.univ.filter (fun γ : Fin (gapLen V s) → Fin J₀ => γ ⟨0, hpos⟩ = α),
                  |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀| ≤ M) ∧
            (∀ α : Fin J₀, ∀ x₀ ∈ I, ∀ y₀ ∈ I,
              ((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) *
                ∑ γ ∈ Finset.univ.filter (fun γ : Fin (gapLen V s) → Fin J₀ => γ ⟨0, hpos⟩ = α),
                  |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀ - nativeCactusSmoothFn hl hJ₀ (children s) γ y₀| ≤
                L * |x₀ - y₀|)) := by
        intro s
        by_cases hpos : 0 < gapLen V s
        · obtain ⟨Ms, Ls, hMs, hLs, hspec⟩ := ih (gapLen V s) (gapLen_lt V s) hpos (children s)
          exact ⟨Ms, Ls, hMs, hLs, fun _ _ hJ₀ => hspec hJ₀⟩
        · exact ⟨1, 0, zero_le_one, le_rfl, fun h => absurd h hpos⟩
      choose Mch Lch hMch_nn hLch_nn hch_spec using hch_ex
      let s0 : Fin V.card := ⟨0, hr⟩
      let t0 : Fin V.card := finCycPrev s0
      let M_tot : ℝ := Mc * ∏ s : Fin V.card, (if 0 < gapLen V s then Mch s else 1)
      let L_tot : ℝ := (Lc * (if 0 < gapLen V t0 then Mch t0 else 1) +
          Mc * (if 0 < gapLen V t0 then Lch t0 else 0)) *
        ∏ s ∈ Finset.univ.erase t0, (if 0 < gapLen V s then Mch s else 1)
      have hM_nn : 0 ≤ M_tot := mul_nonneg hMc_nn (Finset.prod_nonneg fun s _ => by split_ifs; exact hMch_nn s; exact zero_le_one)
      have hL_nn : 0 ≤ L_tot := mul_nonneg
        (add_nonneg (mul_nonneg hLc_nn (by split_ifs; exact hMch_nn t0; exact zero_le_one))
          (mul_nonneg hMc_nn (by split_ifs; exact hLch_nn t0; exact le_rfl)))
        (Finset.prod_nonneg fun s _ => by split_ifs; exact hMch_nn s; exact zero_le_one)
      refine ⟨M_tot, L_tot, hM_nn, hL_nn, fun {J₀} hJ₀ => ?_⟩
      have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
      let μ : Measure ℝ := (qLaw hl : Measure ℝ)
      let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ => μ
      have hprob' : IsProbabilityMeasure μ' := inferInstance
      let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
      let xsFn (x₀ : ℝ) (ys : Fin (V.card - 1) → ℝ) (s : Fin V.card) : ℝ :=
        if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
      -- Helper: for fixed `γ`, the integrand as a function of `(x₀, ys)` is continuous in `x₀`, measurable in `ys`,
      -- and uniformly bounded!
      have hcont : ∀ γ : Fin (k' + 1) → Fin J₀, ContinuousOn (nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ) I := by
        intro γ
        have heq_fn : nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ = fun x₀ =>
            (∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
              else 1) *
            ((J₀ : ℝ) ^ (V.card - 1) *
              ∫ ys : Fin (V.card - 1) → ℝ,
                nativeQCumulantDensity hl (xsFn x₀ ys) *
                  ∏ s : Fin V.card,
                    (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                    (if 0 < gapLen V (finCycPrev s) then
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)
                    else 1) ∂μ') := by
          funext x₀; simp only [nativeCactusSmoothFn]; rfl
        rw [heq_fn]
        refine continuousOn_const.mul (continuousOn_const.mul ?_)
        let G (x₀ : ℝ) (ys : Fin (V.card - 1) → ℝ) : ℝ :=
          nativeQCumulantDensity hl (xsFn x₀ ys) *
            ∏ s : Fin V.card,
              (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
              (if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)
              else 1)
        let B_γ : ℝ := Mc * ∏ s : Fin V.card,
          (if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1)
        intro x₀ hx₀
        rw [ContinuousWithinAt]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B_γ) ?_ ?_ (integrable_const B_γ) ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          have hcoord_m : ∀ s : Fin V.card, Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x ys s) := fun s => by
            dsimp only [xsFn]; split_ifs
            · exact measurable_const
            · exact measurable_pi_apply _
          have hc_aesm : AEStronglyMeasurable (fun ys => nativeQCumulantDensity hl (xsFn x ys)) μ' := by
            have hco : ContinuousOn (fun ys => nativeQCumulantDensity hl (xsFn x ys)) Kpi :=
              (nativeQCumulantDensity_continuousOn hl V.card).comp
                (continuousOn_pi.mpr fun s => by
                  dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                (fun ys hys s _ => by dsimp only [xsFn]; split_ifs; exact hx; exact hys _ (Set.mem_univ _))
            have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
            exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
              ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
          refine hc_aesm.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_)
          have hind_m : AEStronglyMeasurable (fun ys => if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)) μ' := by
            split_ifs
            · exact aestronglyMeasurable_const
            · exact ((coarseCellInd_measurable hl hJ₀ _).comp (hcoord_m s)).aestronglyMeasurable
          have hsm_m : AEStronglyMeasurable (fun ys =>
              if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)
              else 1) μ' := by
            split_ifs with hpos
            · have hcs := (hch_spec (finCycPrev s) hpos hJ₀).1 (gapSubword V γ (finCycPrev s))
              have hco : ContinuousOn (fun ys =>
                  nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)) Kpi :=
                hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                  (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx; exact hys _ (Set.mem_univ _))
              have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
              exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
                ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
            · exact aestronglyMeasurable_const
          exact hind_m.mul hsm_m
        · filter_upwards [self_mem_nhdsWithin] with x hx
          filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
          have hxsI : ∀ s : Fin V.card, xsFn x ys s ∈ I := fun s => by
            dsimp only [xsFn]; split_ifs
            · exact hx
            · exact hys _ (Set.mem_univ _)
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          refine mul_le_mul (nativeQCumulantDensity_abs_le hl hxsI) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
          rw [abs_mul]
          have h1 : |if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)| ≤ 1 := by
            split_ifs
            · simp
            · rw [abs_of_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1]; exact (coarseCellInd_bounds hl hJ₀ _ _).2
          have h2 : |if 0 < gapLen V (finCycPrev s) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)
            else 1| ≤ if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1 := by
            split_ifs with hpos
            · exact (hch_spec (finCycPrev s) hpos hJ₀).2.1 _ _ (hxsI s)
            · simp
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
          have hxs_cont : ContinuousOn (fun x => xsFn x ys) I :=
            continuousOn_pi.mpr fun s => by
              dsimp only [xsFn]; split_ifs
              · exact continuousOn_id
              · exact continuousOn_const
          have hxs_maps : Set.MapsTo (fun x => xsFn x ys) I (Set.pi Set.univ fun _ => I) := fun x hx s _ => by
            dsimp only [xsFn]; split_ifs
            · exact hx
            · exact hys _ (Set.mem_univ _)
          have hG_cont : ContinuousOn (fun x => G x ys) I := by
            refine ((nativeQCumulantDensity_continuousOn hl V.card).comp hxs_cont hxs_maps).mul
              (continuousOn_finset_prod Finset.univ fun s _ => ?_)
            by_cases hs0 : s.val = 0
            · simp only [hs0, ↓reduceIte, one_mul, xsFn, dif_pos hs0]
              split_ifs with hpos
              · exact (hch_spec (finCycPrev s) hpos hJ₀).1 _
              · exact continuousOn_const
            · simp only [hs0, ↓reduceIte, xsFn, dif_neg hs0]
              exact continuousOn_const
          exact hG_cont x₀ hx₀
      -- Now prove the `O(1)` slice-sum bound and Lipschitz bound simultaneously using `splitLabelsEquiv V h0`!
      have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k' := by
        have := card_add_sum_gapLen V h0; omega
      -- Pointwise bound on `|nativeCactusSmoothFn|`: follows immediately from the slice-sum bound!
      have hslice_bd : ∀ (α : Fin J₀) (x₀ : ℝ), x₀ ∈ I →
          ((J₀ : ℝ)⁻¹ ^ k') *
            ∑ γ ∈ Finset.univ.filter (fun γ : Fin (k' + 1) → Fin J₀ => γ ⟨0, Nat.succ_pos k'⟩ = α),
              |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀| ≤ M_tot := by
        intro α x₀ hx₀
        -- Rewrite the filtered sum over `γ` via `splitLabelsEquiv V h0`!
        let e := splitLabelsEquiv (J₀ := J₀) V h0
        let Sγ : Finset (Fin (k' + 1) → Fin J₀) :=
          Finset.univ.filter (fun γ : Fin (k' + 1) → Fin J₀ => γ ⟨0, Nat.succ_pos k'⟩ = α)
        let Sβ : Finset (Fin V.card → Fin J₀) :=
          Finset.univ.filter (fun β : Fin V.card → Fin J₀ => β s0 = α)
        -- For each `γ`, pull `abs` inside the `ys`-integral and bound `|c xs| ≤ Mc`!
        have hpt_int : ∀ γ : Fin (k' + 1) → Fin J₀,
            |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀| ≤
              Mc * (∏ s : Fin V.card,
                if hpos : 0 < gapLen V s then
                  if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                else 1) *
              (J₀ : ℝ) ^ (V.card - 1) *
              ∫ ys : Fin (V.card - 1) → ℝ,
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1)
              ∂μ' := by
          intro γ
          simp only [nativeCactusSmoothFn]
          rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun s _ => by split_ifs <;> positivity),
            abs_of_nonneg (by positivity : 0 ≤ (J₀ : ℝ) ^ (V.card - 1))]
          have h1 : |∫ ys, nativeQCumulantDensity hl (xsFn x₀ ys) *
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)
                  else 1) ∂μ'| ≤
              Mc * ∫ ys, ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) ∂μ' := by
            rw [← integral_const_mul]
            refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_)
            · -- Integrability of RHS
              have hprod_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                  Mc * ∏ s : Fin V.card,
                    (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                    (if 0 < gapLen V (finCycPrev s) then
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                    else 1)) μ' := by
                refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_)
                have hcoord_m : Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x₀ ys s) := by
                  dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _
                have h1m : AEStronglyMeasurable (fun ys => if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) μ' := by
                  split_ifs; exact aestronglyMeasurable_const; exact ((coarseCellInd_measurable hl hJ₀ _).comp hcoord_m).aestronglyMeasurable
                have h2m : AEStronglyMeasurable (fun ys => if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)| else 1) μ' := by
                  split_ifs with hpos
                  · have hcs := (hch_spec (finCycPrev s) hpos hJ₀).1 (gapSubword V γ (finCycPrev s))
                    have hco : ContinuousOn (fun ys =>
                        |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|) Kpi :=
                      (hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                        (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _))).abs
                    have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                    exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
                      ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                  · exact aestronglyMeasurable_const
                exact h1m.mul h2m
              refine (integrable_const (Mc * ∏ s : Fin V.card,
                  if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1)).mono'
                hprod_m ?_
              filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
              have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by
                dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMc_nn (Finset.prod_nonneg fun s _ =>
                mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                  (by split_ifs; exact abs_nonneg _; exact zero_le_one)))]
              refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun s _ =>
                mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                  (by split_ifs; exact abs_nonneg _; exact zero_le_one)) fun s _ => ?_) hMc_nn
              have hb1 : (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) ≤ 1 := by
                split_ifs; exact le_rfl; exact (coarseCellInd_bounds hl hJ₀ _ _).2
              have hb2 : (if 0 < gapLen V (finCycPrev s) then
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)| else 1) ≤
                  if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1 := by
                split_ifs with hpos; exact (hch_spec (finCycPrev s) hpos hJ₀).2.1 _ _ (hxsI s); exact le_rfl
              exact (mul_le_mul hb1 hb2 (by split_ifs; exact abs_nonneg _; exact zero_le_one) zero_le_one).trans_eq (one_mul _)
            · filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
              have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by
                dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
              rw [abs_mul, Finset.abs_prod]
              refine mul_le_mul (nativeQCumulantDensity_abs_le hl hxsI) (le_of_eq ?_)
                (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
              refine Finset.prod_congr rfl fun s _ => ?_
              rw [abs_mul]
              congr 1
              · split_ifs; simp; exact abs_of_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1
              · split_ifs; rfl; simp
          have hprod_nn : 0 ≤ ∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
              else 1 := Finset.prod_nonneg fun s _ => by split_ifs <;> positivity
          have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hprod_nn (by positivity : 0 ≤ (J₀ : ℝ) ^ (V.card - 1)))
          rw [← mul_assoc]
          exact hmul.trans_eq (by ring)
        -- Now sum `hpt_int γ` over `γ ∈ Sγ`, factor `∫ ys` using `Measure.pi`, and sum over `γ_s` BEFORE integrating `ys`!
        have hsum_step : ∑ γ ∈ Sγ, |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀| ≤
            Mc * (J₀ : ℝ) ^ (V.card - 1) *
              ∑ β ∈ Sβ, ∫ ys : Fin (V.card - 1) → ℝ,
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
                  (if hpos : 0 < gapLen V (finCycPrev s) then
                    (J₀ : ℝ) * ∑ γs ∈ Finset.univ.filter
                      (fun γs : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γs ⟨0, hpos⟩ = β s),
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
                  else 1) ∂μ' := by
          -- First sum `hpt_int` over `γ ∈ Sγ` and reindex via `e = splitLabelsEquiv V h0`!
          refine (Finset.sum_le_sum fun γ _ => hpt_int γ).trans ?_
          have hbij : (∑ γ ∈ Sγ, Mc * (∏ s : Fin V.card,
                if hpos : 0 < gapLen V s then
                  if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                else 1) * (J₀ : ℝ) ^ (V.card - 1) *
              ∫ ys, ∏ s : Fin V.card,
                (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                (if 0 < gapLen V (finCycPrev s) then
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                else 1) ∂μ') =
              Mc * (J₀ : ℝ) ^ (V.card - 1) *
              ∑ β ∈ Sβ, ∑ γs : (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀),
                ∫ ys, ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
                  (if hpos : 0 < gapLen V (finCycPrev s) then
                    (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) ∂μ' := by
            rw [Finset.mul_sum]
            have hbi : (∑ γ ∈ Sγ, Mc * (∏ s : Fin V.card,
                  if hpos : 0 < gapLen V s then
                    if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                  else 1) * (J₀ : ℝ) ^ (V.card - 1) *
                ∫ ys, ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) ∂μ') =
                ∑ p ∈ Sβ ×ˢ (Finset.univ : Finset (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀)),
                  Mc * (J₀ : ℝ) ^ (V.card - 1) *
                  ∫ ys, ∏ s : Fin V.card,
                    (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (p.1 s) (xsFn x₀ ys s)) *
                    (if hpos : 0 < gapLen V (finCycPrev s) then
                      (if p.2 (finCycPrev s) ⟨0, hpos⟩ = p.1 s then (J₀ : ℝ) else 0) *
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (p.2 (finCycPrev s)) (xsFn x₀ ys s)|
                    else 1) ∂μ' := by
              refine Finset.sum_bij (fun γ _ => e γ) ?_ ?_ ?_ ?_
              · intro γ hγ
                rw [Finset.mem_product, Finset.mem_filter]
                refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
                dsimp [e, splitLabelsEquiv]; rw [outerBlockLabels_zero V h0]
                exact (Finset.mem_filter.mp hγ).2
              · intro a _ b _ hab; exact e.injective hab
              · intro p hp
                refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
                rw [Finset.mem_product, Finset.mem_filter] at hp
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                have h1 : outerBlockLabels V (e.symm p) s0 = (e (e.symm p)).1 s0 := rfl
                rw [outerBlockLabels_zero V h0, e.apply_symm_apply] at h1
                rw [h1]; exact hp.1.2
              · intro γ _
                have hcyc : (∏ s : Fin V.card,
                      if hpos : 0 < gapLen V s then
                        if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                      else 1) =
                    ∏ s : Fin V.card,
                      if hpos : 0 < gapLen V (finCycPrev s) then
                        if gapSubword V γ (finCycPrev s) ⟨0, hpos⟩ = outerBlockLabels V γ s then (J₀ : ℝ) else 0
                      else 1 := by
                  refine (Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_).symm
                  change (if hpos : 0 < gapLen V (finCycPrev s) then
                      if gapSubword V γ (finCycPrev s) ⟨0, hpos⟩ = outerBlockLabels V γ s then (J₀ : ℝ) else 0 else 1) =
                    if hpos : 0 < gapLen V (finCycPrev s) then
                      if γ (gapLeftIdx V (finCycPrev s) hpos) = γ (gapRightIdx (Nat.succ_pos k') V (finCycPrev s)) then (J₀ : ℝ) else 0 else 1
                  by_cases hpos : 0 < gapLen V (finCycPrev s)
                  · simp only [dif_pos hpos, gapSubword_zero V γ (finCycPrev s) hpos,
                      gapRightIdx_eq_outerIdx_finCycNext V h0 (finCycPrev s), finCycNext_finCycPrev s]
                    rfl
                  · simp only [dif_neg hpos]
                simp only [e, splitLabelsEquiv, Equiv.coe_fn_mk]
                rw [hcyc, mul_right_comm Mc, mul_assoc (Mc * (J₀ : ℝ) ^ (V.card - 1)), ← integral_const_mul]
                congr 1
                refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
                dsimp only
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun s _ => ?_
                unfold outerBlockLabels
                split_ifs <;> ring
            rw [hbi, Finset.sum_product]
            refine Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]
          rw [hbij]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => le_of_eq ?_) (by positivity)
          -- Push `∑ γs` inside `∫ ys`!
          have hint_each : ∀ γs : (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀),
              Integrable (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
                  (if hpos : 0 < gapLen V (finCycPrev s) then
                    (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1)) μ' := by
            intro γs
            have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
                  (if hpos : 0 < gapLen V (finCycPrev s) then
                    (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1)) μ' := by
              refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_
              have hcoord_m : Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x₀ ys s) := by
                dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _
              have h1m : AEStronglyMeasurable (fun ys => if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) μ' := by
                split_ifs; exact aestronglyMeasurable_const; exact ((coarseCellInd_measurable hl hJ₀ _).comp hcoord_m).aestronglyMeasurable
              have h2m : AEStronglyMeasurable (fun ys => if hpos : 0 < gapLen V (finCycPrev s) then
                  (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)| else 1) μ' := by
                by_cases hpos : 0 < gapLen V (finCycPrev s)
                · simp only [dif_pos hpos]
                  refine aestronglyMeasurable_const.mul ?_
                  have hcs := (hch_spec (finCycPrev s) hpos hJ₀).1 (γs (finCycPrev s))
                  have hco : ContinuousOn (fun ys =>
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)|) Kpi :=
                    (hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                      (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _))).abs
                  have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                  exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
                    ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                · simp only [dif_neg hpos]; exact aestronglyMeasurable_const
              exact h1m.mul h2m
            refine (integrable_const (∏ s : Fin V.card,
                if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s)) else 1)).mono'
              hpm ?_
            filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
            have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by
              dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun s _ =>
              mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                (by split_ifs <;> positivity))]
            refine Finset.prod_le_prod (fun s _ =>
              mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                (by split_ifs <;> positivity)) fun s _ => ?_
            have hb1 : (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) ≤ 1 := by
              split_ifs; exact le_rfl; exact (coarseCellInd_bounds hl hJ₀ _ _).2
            have hb2 : (if hpos : 0 < gapLen V (finCycPrev s) then
                (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
                |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)| else 1) ≤
                if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s)) else 1 := by
              split_ifs with hpos heq
              · exact mul_le_mul_of_nonneg_left ((hch_spec (finCycPrev s) hpos hJ₀).2.1 _ _ (hxsI s)) hJ₀pos.le
              · rw [zero_mul]; exact mul_nonneg hJ₀pos.le (mul_nonneg (by positivity) (hMch_nn _))
              · exact le_rfl
            exact (mul_le_mul hb1 hb2 (by split_ifs <;> positivity) zero_le_one).trans_eq (one_mul _)
          rw [← integral_finset_sum Finset.univ (fun γs _ => hint_each γs)]
          refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
          -- Factor `∑ γs, ∏ s, ...` using `Fintype.prod_sum` (after reindexing `γs` by `finCycPrev`)!
          let eRot : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀) ≃
              (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀) :=
            { toFun := fun f s => cast (by rw [finCycPrev_finCycNext]) (f (finCycNext s))
              invFun := fun g s => g (finCycPrev s)
              left_inv := fun f => by
                funext s; dsimp only
                have hcongr : ∀ (a b : Fin V.card) (hab : a = b) (x : Fin (gapLen V (finCycPrev a)) → Fin J₀),
                    cast (by rw [hab]) x = x := fun a b hab x => by subst hab; rfl
                have hnext : finCycNext (finCycPrev s) = s := finCycNext_finCycPrev s
                have hc : ∀ (a b : Fin V.card) (hab : a = b),
                    cast (by rw [hab]) (f a) = f b := fun a b hab => by subst hab; rfl
                exact hc _ _ hnext
              right_inv := fun g => by
                funext s; dsimp only
                have hc : ∀ (a b : Fin V.card) (hab : a = b),
                    cast (by rw [hab]) (g a) = g b := fun a b hab => by subst hab; rfl
                exact hc _ _ (finCycPrev_finCycNext s) }
          have hrot_app : ∀ (f : ∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀) (s : Fin V.card),
              eRot f (finCycPrev s) = f s := fun f s => congrFun (eRot.left_inv f) s
          dsimp only
          rw [← eRot.sum_comp]
          simp_rw [hrot_app]
          have hps := (Fintype.prod_sum (fun (s : Fin V.card) (γs : Fin (gapLen V (finCycPrev s)) → Fin J₀) =>
            (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
            (if hpos : 0 < gapLen V (finCycPrev s) then
              (if γs ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
              |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
            else 1))).symm
          rw [hps]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          split_ifs with hpos
          · rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> ring
          · simp [Fintype.card_fun, Fintype.card_fin, Nat.eq_zero_of_not_pos hpos]
        -- Bound each gap sum by `J₀^(gapLen V (finCycPrev s)) * Mch (finCycPrev s)`, then integrate `∏_{s≠0} ind`!
        have hbeta_le : ∀ β ∈ Sβ,
            (∫ ys : Fin (V.card - 1) → ℝ,
              ∏ s : Fin V.card,
                (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) *
                (if hpos : 0 < gapLen V (finCycPrev s) then
                  (J₀ : ℝ) * ∑ γs ∈ Finset.univ.filter
                    (fun γs : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γs ⟨0, hpos⟩ = β s),
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
                else 1) ∂μ') ≤
            (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
              (∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1) *
              ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) := by
          intro β _
          let C_gaps : ℝ := (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
            ∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1
          have hC_gaps_eq : C_gaps = ∏ s : Fin V.card,
              if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) else 1 := by
            dsimp [C_gaps]
            rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
            refine (Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_).symm
            change (if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) else 1) =
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * (if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1)
            split_ifs with hpos
            · rfl
            · rw [Nat.eq_zero_of_not_pos hpos, pow_zero, mul_one]
          have hprod_ind_int : ∫ ys : Fin (V.card - 1) → ℝ,
              (∏ s : Fin V.card, if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) ∂μ' =
              (J₀ : ℝ)⁻¹ ^ (V.card - 1) := by
            have hrew : (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s : Fin V.card, if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) =
                fun ys => ∏ t : Fin (V.card - 1), coarseCellInd hl hJ₀ (β ⟨t.val + 1, by have := t.isLt; omega⟩) (ys t) := by
              funext ys
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
              simp only [s0, ↓reduceIte, one_mul]
              refine Finset.prod_bij (fun s hs => ⟨s.val - 1, by have := s.isLt; have hne : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h); omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb hab => by
                  have ha0 : a.val ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
                  have hb0 : b.val ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
                  have hv := congrArg Fin.val hab; dsimp only at hv; exact Fin.ext (by omega))
                (fun t _ => ⟨⟨t.val + 1, by have := t.isLt; omega⟩,
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [s0] at this; omega, Finset.mem_univ _⟩,
                  Fin.ext (by simp)⟩)
                (fun s hs => by
                  have hs0 : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
                  simp only [hs0, ↓reduceIte, xsFn, dif_neg hs0]
                  congr 2; exact Fin.ext (by dsimp only; omega))
            rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod]
            dsimp only [μ]
            simp_rw [integral_coarseCellInd hl hJ₀]
            simp
          have hint_upper : Integrable (fun ys : Fin (V.card - 1) → ℝ =>
              C_gaps * ∏ s : Fin V.card, if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) μ' := by
            have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                C_gaps * ∏ s : Fin V.card, if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) μ' :=
              aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => by
                by_cases hs : s.val = 0
                · simp only [if_pos hs]; exact aestronglyMeasurable_const
                · simp only [if_neg hs, xsFn, dif_neg hs]
                  exact ((coarseCellInd_measurable hl hJ₀ _).comp (measurable_pi_apply _)).aestronglyMeasurable)
            refine (integrable_const C_gaps).mono' hpm (Eventually.of_forall fun ys => ?_)
            have hCnn : 0 ≤ C_gaps := mul_nonneg (by positivity) (Finset.prod_nonneg fun s _ => by split_ifs; exact hMch_nn s; exact zero_le_one)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn (Finset.prod_nonneg fun s _ => by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1))]
            exact mul_le_of_le_one_right hCnn (Finset.prod_le_one (fun s _ => by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
              (fun s _ => by split_ifs; exact le_rfl; exact (coarseCellInd_bounds hl hJ₀ _ _).2))
          calc ∫ ys, _ ∂μ'
              ≤ ∫ ys, C_gaps * (∏ s : Fin V.card, if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) ∂μ' := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun ys => Finset.prod_nonneg fun s _ =>
                    mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                      (by split_ifs; exact mul_nonneg hJ₀pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _); exact zero_le_one))
                  hint_upper ?_
                filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
                have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by
                  dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
                rw [hC_gaps_eq, ← Finset.prod_mul_distrib]
                refine Finset.prod_le_prod (fun s _ =>
                    mul_nonneg (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                      (by split_ifs; exact mul_nonneg hJ₀pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _); exact zero_le_one))
                  fun s _ => ?_
                rw [mul_comm (if 0 < gapLen V (finCycPrev s) then _ else 1)]
                refine mul_le_mul_of_nonneg_left ?_ (by split_ifs; exact zero_le_one; exact (coarseCellInd_bounds hl hJ₀ _ _).1)
                split_ifs with hpos
                · have hih_s := (hch_spec (finCycPrev s) hpos hJ₀).2.2.1 (β s) (xsFn x₀ ys s) (hxsI s)
                  have hpow_eq : (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * ((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) = (J₀ : ℝ) :=
                    pow_mul_inv_pow_pred hJ₀pos.ne' hpos
                  calc (J₀ : ℝ) * ∑ γs ∈ _, _
                      = (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * (((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) * ∑ γs ∈ _, _) := by
                          rw [← mul_assoc, hpow_eq]
                    _ ≤ (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) :=
                          mul_le_mul_of_nonneg_left hih_s (by positivity)
                · exact le_rfl
            _ = C_gaps * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) := by
                rw [integral_const_mul, hprod_ind_int]
        have hSβ_card : Sβ.card = J₀ ^ (V.card - 1) := by
          let eβ : (Fin (V.card - 1) → Fin J₀) ≃ {β : Fin V.card → Fin J₀ // β s0 = α} :=
            { toFun := fun g => ⟨fun s => if hs : s.val = 0 then α else g ⟨s.val - 1, by have := s.isLt; omega⟩, by simp [s0]⟩
              invFun := fun f t => f.1 ⟨t.val + 1, by have := t.isLt; omega⟩
              left_inv := fun g => by funext t; simp
              right_inv := fun f => Subtype.ext (by
                funext s; by_cases hs : s.val = 0
                · simp only [dif_pos hs]; have hs_eq : s = s0 := Fin.ext hs; rw [hs_eq, f.2]
                · simp only [dif_neg hs]; exact congrArg f.1 (Fin.ext (by dsimp only; omega))) }
          have h1 := Fintype.card_congr eβ
          simp only [Fintype.card_fun, Fintype.card_fin] at h1
          have h2 : Fintype.card {β : Fin V.card → Fin J₀ // β s0 = α} = Sβ.card := Fintype.card_subtype _
          omega
        calc ((J₀ : ℝ)⁻¹ ^ k') * ∑ γ ∈ Sγ, |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀|
            ≤ ((J₀ : ℝ)⁻¹ ^ k') * (Mc * (J₀ : ℝ) ^ (V.card - 1) *
                ∑ _β ∈ Sβ, ((J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
                  (∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1) * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)))) :=
              mul_le_mul_of_nonneg_left (hsum_step.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbeta_le) (by positivity))) (by positivity)
          _ = M_tot := by
              rw [Finset.sum_const, hSβ_card, nsmul_eq_mul, Nat.cast_pow]
              have hcanc1 : (J₀ : ℝ) ^ (V.card - 1) * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hJ₀pos.ne', one_pow]
              have hcanc2 : ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s)) = 1 := by
                rw [← pow_add, hpow_sum, ← mul_pow, inv_mul_cancel₀ hJ₀pos.ne', one_pow]
              dsimp only [M_tot]
              calc ((J₀ : ℝ)⁻¹ ^ k') * (Mc * (J₀ : ℝ) ^ (V.card - 1) * ((J₀ : ℝ) ^ (V.card - 1) *
                      ((J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) * (∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1) *
                        ((J₀ : ℝ)⁻¹ ^ (V.card - 1)))))
                  = (((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s))) *
                    ((J₀ : ℝ) ^ (V.card - 1) * ((J₀ : ℝ)⁻¹ ^ (V.card - 1))) *
                    (Mc * ∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1) := by ring
                _ = Mc * ∏ s : Fin V.card, if 0 < gapLen V s then Mch s else 1 := by rw [hcanc1, hcanc2]; ring
      -- Pointwise bound immediately follows from `hslice_bd` (one term of the nonnegative sum)!
      have hpt_bd : ∀ γ : Fin (k' + 1) → Fin J₀, ∀ x₀ ∈ I,
          |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀| ≤ (J₀ : ℝ) ^ k' * M_tot := by
        intro γ x₀ hx₀
        have hsl := hslice_bd (γ ⟨0, Nat.succ_pos k'⟩) x₀ hx₀
        have hmem : γ ∈ Finset.univ.filter (fun γ' : Fin (k' + 1) → Fin J₀ => γ' ⟨0, Nat.succ_pos k'⟩ = γ ⟨0, Nat.succ_pos k'⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hsingle : |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀| ≤
            ∑ γ' ∈ Finset.univ.filter (fun γ' : Fin (k' + 1) → Fin J₀ => γ' ⟨0, Nat.succ_pos k'⟩ = γ ⟨0, Nat.succ_pos k'⟩),
              |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ' x₀| :=
          Finset.single_le_sum
            (f := fun γ' => |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ' x₀|)
            (fun _ _ => abs_nonneg _) hmem
        calc |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀|
            = (J₀ : ℝ) ^ k' * (((J₀ : ℝ)⁻¹ ^ k') * |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀|) := by
                rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ₀pos.ne', one_pow, one_mul]
          _ ≤ (J₀ : ℝ) ^ k' * M_tot :=
              mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hsl) (by positivity)
      -- Slice-sum Lipschitz bound: only `c(x₀, ys)` and the `t0 = finCycPrev 0` child depend on `x₀`!
      have hslice_lip : ∀ (α : Fin J₀) (x₀ : ℝ), x₀ ∈ I → ∀ (y₀ : ℝ), y₀ ∈ I →
          ((J₀ : ℝ)⁻¹ ^ k') *
            ∑ γ ∈ Finset.univ.filter (fun γ : Fin (k' + 1) → Fin J₀ => γ ⟨0, Nat.succ_pos k'⟩ = α),
              |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀ -
                nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ y₀| ≤
            L_tot * |x₀ - y₀| := by
        intro α x₀ hx₀ y₀ hy₀
        let e := splitLabelsEquiv (J₀ := J₀) V h0
        let Sγ : Finset (Fin (k' + 1) → Fin J₀) :=
          Finset.univ.filter (fun γ : Fin (k' + 1) → Fin J₀ => γ ⟨0, Nat.succ_pos k'⟩ = α)
        let Sβ : Finset (Fin V.card → Fin J₀) :=
          Finset.univ.filter (fun β : Fin V.card → Fin J₀ => β s0 = α)
        -- For each `γ`, split `nativeCactusSmoothFn γ x₀ - nativeCactusSmoothFn γ y₀` using
        -- `c(x₀,ys) H₀(x₀) - c(y₀,ys) H₀(y₀) = (c(x₀,ys) - c(y₀,ys)) H₀(x₀) + c(y₀,ys) (H₀(x₀) - H₀(y₀))`!
        let H0 (γ : Fin (k' + 1) → Fin J₀) (x : ℝ) : ℝ :=
          if 0 < gapLen V t0 then
            nativeCactusSmoothFn hl hJ₀ (children t0) (gapSubword V γ t0) x
          else 1
        let restProd (γ : Fin (k' + 1) → Fin J₀) (ys : Fin (V.card - 1) → ℝ) : ℝ :=
          ∏ s ∈ Finset.univ.erase s0,
            coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
            (if 0 < gapLen V (finCycPrev s) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)
            else 1)
        let restProdAbs (β : Fin V.card → Fin J₀) (γs : ∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀)
            (ys : Fin (V.card - 1) → ℝ) : ℝ :=
          ∏ s ∈ Finset.univ.erase s0,
            coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s) *
            (if hpos : 0 < gapLen V (finCycPrev s) then
              (if γs (finCycPrev s) ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0) *
              |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (γs (finCycPrev s)) (xsFn x₀ ys s)|
            else 1)
        have hxs_rest_eq : ∀ (s : Fin V.card), s ≠ s0 → ∀ ys, xsFn y₀ ys s = xsFn x₀ ys s := by
          intro s hs ys; have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h); simp [xsFn, hs0]
        have hpt_lip : ∀ γ : Fin (k' + 1) → Fin J₀,
            |nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ x₀ -
              nativeCactusSmoothFn hl hJ₀ (.node V h0 children) γ y₀| ≤
            (∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
              else 1) *
            (J₀ : ℝ) ^ (V.card - 1) *
            (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
            ∫ ys : Fin (V.card - 1) → ℝ,
              ∏ s ∈ Finset.univ.erase s0,
                coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                (if 0 < gapLen V (finCycPrev s) then
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                else 1) ∂μ' := by
          intro γ
          simp only [nativeCactusSmoothFn]
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun s _ => by split_ifs <;> positivity),
            abs_of_nonneg (by positivity : 0 ≤ (J₀ : ℝ) ^ (V.card - 1))]
          have hnode_int : ∀ x ∈ I, Integrable (fun ys : Fin (V.card - 1) → ℝ =>
              nativeQCumulantDensity hl (xsFn x ys) *
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)
                  else 1)) μ' := by
            intro x hx
            have hco : ContinuousOn (fun ys => nativeQCumulantDensity hl (xsFn x ys)) Kpi :=
              (nativeQCumulantDensity_continuousOn hl V.card).comp
                (continuousOn_pi.mpr fun s => by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                (fun ys hys s _ => by dsimp only [xsFn]; split_ifs; exact hx; exact hys _ (Set.mem_univ _))
            have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
            have hc_aesm : AEStronglyMeasurable (fun ys => nativeQCumulantDensity hl (xsFn x ys)) μ' :=
              ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
                ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
            have haesm : AEStronglyMeasurable (fun ys => nativeQCumulantDensity hl (xsFn x ys) *
                ∏ s : Fin V.card,
                  (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)
                  else 1)) μ' := by
              refine hc_aesm.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_)
              have hcoord_m : Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x ys s) := by
                dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _
              have h1m : AEStronglyMeasurable (fun ys => if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)) μ' := by
                split_ifs; exact aestronglyMeasurable_const; exact ((coarseCellInd_measurable hl hJ₀ _).comp hcoord_m).aestronglyMeasurable
              have h2m : AEStronglyMeasurable (fun ys => if 0 < gapLen V (finCycPrev s) then
                  nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s) else 1) μ' := by
                split_ifs with hpos
                · have hcs := (hch_spec (finCycPrev s) hpos hJ₀).1 (gapSubword V γ (finCycPrev s))
                  have hco' : ContinuousOn (fun ys =>
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s)) Kpi :=
                    hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                      (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx; exact hys _ (Set.mem_univ _))
                  exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco'.aestronglyMeasurable hms)).congr
                    ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                · exact aestronglyMeasurable_const
              exact h1m.mul h2m
            refine (integrable_const (Mc * ∏ s : Fin V.card,
                if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1)).mono'
              haesm ?_
            filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
            have hxsI : ∀ s : Fin V.card, xsFn x ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hx; exact hys _ (Set.mem_univ _)
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            refine mul_le_mul (nativeQCumulantDensity_abs_le hl hxsI) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_)
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
            rw [abs_mul]
            have hb1 : |if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x ys s)| ≤ 1 := by
              split_ifs; simp; rw [abs_of_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1]; exact (coarseCellInd_bounds hl hJ₀ _ _).2
            have hb2 : |if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x ys s) else 1| ≤
                if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1 := by
              split_ifs with hpos; exact (hch_spec (finCycPrev s) hpos hJ₀).2.1 _ _ (hxsI s); simp
            exact (mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hsub_int : |∫ ys, nativeQCumulantDensity hl (xsFn x₀ ys) *
                (∏ s : Fin V.card,
                  (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)
                  else 1)) ∂μ' -
              ∫ ys, nativeQCumulantDensity hl (xsFn y₀ ys) *
                (∏ s : Fin V.card,
                  (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn y₀ ys s)) *
                  (if 0 < gapLen V (finCycPrev s) then
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn y₀ ys s)
                  else 1)) ∂μ'| ≤
              (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
                ∫ ys, ∏ s ∈ Finset.univ.erase s0,
                  coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) ∂μ' := by
            rw [← integral_sub (hnode_int x₀ hx₀) (hnode_int y₀ hy₀), ← integral_const_mul]
            refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_)
            · have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                  (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
                  ∏ s ∈ Finset.univ.erase s0,
                    coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                    (if 0 < gapLen V (finCycPrev s) then
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                    else 1)) μ' := by
                refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod _ fun s _ => ?_)
                have hcoord_m : Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x₀ ys s) := by
                  dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _
                have h1m := ((coarseCellInd_measurable hl hJ₀ (γ (outerIdx V s))).comp hcoord_m).aestronglyMeasurable (μ := μ')
                have h2m : AEStronglyMeasurable (fun ys => if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)| else 1) μ' := by
                  split_ifs with hpos
                  · have hcs := (hch_spec (finCycPrev s) hpos hJ₀).1 (gapSubword V γ (finCycPrev s))
                    have hco' : ContinuousOn (fun ys =>
                        |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|) Kpi :=
                      (hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                        (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _))).abs
                    have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                    exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco'.aestronglyMeasurable hms)).congr
                      ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                  · exact aestronglyMeasurable_const
                exact h1m.mul h2m
              refine (integrable_const ((Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
                  ∏ s ∈ Finset.univ.erase s0, if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1)).mono'
                hpm ?_
              filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
              have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
              have hCnn : 0 ≤ Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀| := by positivity
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn (Finset.prod_nonneg fun s _ =>
                mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1 (by split_ifs; exact abs_nonneg _; exact zero_le_one)))]
              refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun s _ =>
                mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1 (by split_ifs; exact abs_nonneg _; exact zero_le_one)) fun s _ => ?_) hCnn
              exact (mul_le_mul (coarseCellInd_bounds hl hJ₀ _ _).2
                (by split_ifs with hpos; exact (hch_spec (finCycPrev s) hpos hJ₀).2.1 _ _ (hxsI s); exact le_rfl)
                (by split_ifs; exact abs_nonneg _; exact zero_le_one) zero_le_one).trans_eq (one_mul _)
            · filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
              have hxsI1 : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
              have hxsI2 : ∀ s : Fin V.card, xsFn y₀ ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hy₀; exact hys _ (Set.mem_univ _)
              have hprod_x₀ : (∏ s : Fin V.card,
                    (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s)) *
                    (if 0 < gapLen V (finCycPrev s) then
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s) else 1)) =
                  H0 γ x₀ * restProd γ ys := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
                have hs0_eq : (if s0.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s0)) (xsFn x₀ ys s0)) *
                    (if 0 < gapLen V (finCycPrev s0) then
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s0)) (gapSubword V γ (finCycPrev s0)) (xsFn x₀ ys s0) else 1) =
                    H0 γ x₀ := by simp [s0, t0, H0, xsFn]
                rw [hs0_eq]; congr 1
                refine Finset.prod_congr rfl fun s hs => ?_
                have hne : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
                rw [if_neg hne]
              have hprod_y₀ : (∏ s : Fin V.card,
                    (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn y₀ ys s)) *
                    (if 0 < gapLen V (finCycPrev s) then
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn y₀ ys s) else 1)) =
                  H0 γ y₀ * restProd γ ys := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
                have hs0_eq : (if s0.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (γ (outerIdx V s0)) (xsFn y₀ ys s0)) *
                    (if 0 < gapLen V (finCycPrev s0) then
                      nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s0)) (gapSubword V γ (finCycPrev s0)) (xsFn y₀ ys s0) else 1) =
                    H0 γ y₀ := by simp [s0, t0, H0, xsFn]
                rw [hs0_eq]; congr 1
                refine Finset.prod_congr rfl fun s hs => ?_
                have hne : s ≠ s0 := Finset.ne_of_mem_erase hs
                have hne0 : s.val ≠ 0 := fun h => hne (Fin.ext h)
                rw [if_neg hne0, hxs_rest_eq s hne ys]
              rw [hprod_x₀, hprod_y₀]
              have hdiff_eq : nativeQCumulantDensity hl (xsFn x₀ ys) * (H0 γ x₀ * restProd γ ys) -
                  nativeQCumulantDensity hl (xsFn y₀ ys) * (H0 γ y₀ * restProd γ ys) =
                  ((nativeQCumulantDensity hl (xsFn x₀ ys) - nativeQCumulantDensity hl (xsFn y₀ ys)) * H0 γ x₀ +
                    nativeQCumulantDensity hl (xsFn y₀ ys) * (H0 γ x₀ - H0 γ y₀)) * restProd γ ys := by ring
              rw [hdiff_eq, abs_mul]
              have hc_lip_pt : |nativeQCumulantDensity hl (xsFn x₀ ys) - nativeQCumulantDensity hl (xsFn y₀ ys)| ≤ Lc * |x₀ - y₀| := by
                have h1 := nativeQCumulantDensity_lipschitz hl hxsI1 hxsI2
                have hsum_xy : (∑ s : Fin V.card, |xsFn x₀ ys s - xsFn y₀ ys s|) = |x₀ - y₀| := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s0)]
                  have hrest0 : (∑ s ∈ Finset.univ.erase s0, |xsFn x₀ ys s - xsFn y₀ ys s|) = 0 :=
                    Finset.sum_eq_zero fun s hs => by rw [hxs_rest_eq s (Finset.ne_of_mem_erase hs) ys, sub_self, abs_zero]
                  rw [hrest0, add_zero]; simp [s0, xsFn]
                rw [hsum_xy] at h1
                exact h1
              have h1 : |(nativeQCumulantDensity hl (xsFn x₀ ys) - nativeQCumulantDensity hl (xsFn y₀ ys)) * H0 γ x₀ +
                    nativeQCumulantDensity hl (xsFn y₀ ys) * (H0 γ x₀ - H0 γ y₀)| ≤
                  Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀| :=
                (abs_add_le _ _).trans (by
                  rw [abs_mul, abs_mul]
                  exact add_le_add
                    (mul_le_mul_of_nonneg_right hc_lip_pt (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right (nativeQCumulantDensity_abs_le hl hxsI2) (abs_nonneg _)))
              have h2 : |restProd γ ys| = ∏ s ∈ Finset.univ.erase s0,
                  coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) := by
                dsimp only [restProd]; rw [Finset.abs_prod]
                refine Finset.prod_congr rfl fun s _ => ?_
                rw [abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1]
                congr 1; split_ifs; rfl; simp
              rw [h2]
              exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun s _ =>
                mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1 (by split_ifs; exact abs_nonneg _; exact zero_le_one))
          have hJpow_nn : 0 ≤ (J₀ : ℝ) ^ (V.card - 1) := by positivity
          have hprod_nn : 0 ≤ ∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
              else 1 := Finset.prod_nonneg fun s _ => by split_ifs <;> positivity
          have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_int hJpow_nn) hprod_nn
          refine hstep1.trans_eq ?_; ring
        -- Now sum `hpt_lip γ` over `γ ∈ Sγ`, split via `splitLabelsEquiv V h0`, and factor the `t0`-gap from the rest!
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hpt_lip γ) (by positivity)).trans ?_
        -- Reindex `∑ γ ∈ Sγ` via `e = splitLabelsEquiv V h0`!
        let f0 (γ0 : Fin (gapLen V t0) → Fin J₀) : ℝ :=
          if hpos : 0 < gapLen V t0 then
            (if γ0 ⟨0, hpos⟩ = α then (J₀ : ℝ) else 0) *
            (Lc * |x₀ - y₀| * |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀| +
              Mc * |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀ - nativeCactusSmoothFn hl hJ₀ (children t0) γ0 y₀|)
          else Lc * |x₀ - y₀|
        have hf0_sum : ∑ γ0 : Fin (gapLen V t0) → Fin J₀, f0 γ0 ≤
            (J₀ : ℝ) ^ (gapLen V t0) *
              (Lc * (if 0 < gapLen V t0 then Mch t0 else 1) + Mc * (if 0 < gapLen V t0 then Lch t0 else 0)) *
              |x₀ - y₀| := by
          by_cases hpos : 0 < gapLen V t0
          · simp only [f0, dif_pos hpos, if_pos hpos]
            have hfilt : (∑ γ0 : Fin (gapLen V t0) → Fin J₀,
                (if γ0 ⟨0, hpos⟩ = α then (J₀ : ℝ) else 0) *
                (Lc * |x₀ - y₀| * |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀| +
                  Mc * |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀ - nativeCactusSmoothFn hl hJ₀ (children t0) γ0 y₀|)) =
                (J₀ : ℝ) * (Lc * |x₀ - y₀| * ∑ γ0 ∈ Finset.univ.filter (fun γ0 : Fin (gapLen V t0) → Fin J₀ => γ0 ⟨0, hpos⟩ = α),
                    |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀| +
                  Mc * ∑ γ0 ∈ Finset.univ.filter (fun γ0 : Fin (gapLen V t0) → Fin J₀ => γ0 ⟨0, hpos⟩ = α),
                    |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀ - nativeCactusSmoothFn hl hJ₀ (children t0) γ0 y₀|) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, Finset.sum_filter]
              refine Finset.sum_congr rfl fun γ0 _ => by split_ifs <;> ring
            rw [hfilt]
            have hpow_eq : (J₀ : ℝ) ^ (gapLen V t0) * ((J₀ : ℝ)⁻¹ ^ (gapLen V t0 - 1)) = (J₀ : ℝ) :=
              pow_mul_inv_pow_pred hJ₀pos.ne' hpos
            have h1 := (hch_spec t0 hpos hJ₀).2.2.1 α x₀ hx₀
            have h2 := (hch_spec t0 hpos hJ₀).2.2.2 α x₀ hx₀ y₀ hy₀
            have h1' : (J₀ : ℝ) * ∑ γ0 ∈ Finset.univ.filter (fun γ0 : Fin (gapLen V t0) → Fin J₀ => γ0 ⟨0, hpos⟩ = α),
                |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀| ≤ (J₀ : ℝ) ^ (gapLen V t0) * Mch t0 := by
              calc (J₀ : ℝ) * ∑ γ0 ∈ _, _
                  = (J₀ : ℝ) ^ (gapLen V t0) * (((J₀ : ℝ)⁻¹ ^ (gapLen V t0 - 1)) * ∑ γ0 ∈ _, _) := by
                      rw [← mul_assoc, hpow_eq]
                _ ≤ (J₀ : ℝ) ^ (gapLen V t0) * Mch t0 := mul_le_mul_of_nonneg_left h1 (by positivity)
            have h2' : (J₀ : ℝ) * ∑ γ0 ∈ Finset.univ.filter (fun γ0 : Fin (gapLen V t0) → Fin J₀ => γ0 ⟨0, hpos⟩ = α),
                |nativeCactusSmoothFn hl hJ₀ (children t0) γ0 x₀ - nativeCactusSmoothFn hl hJ₀ (children t0) γ0 y₀| ≤
                (J₀ : ℝ) ^ (gapLen V t0) * (Lch t0 * |x₀ - y₀|) := by
              calc (J₀ : ℝ) * ∑ γ0 ∈ _, _
                  = (J₀ : ℝ) ^ (gapLen V t0) * (((J₀ : ℝ)⁻¹ ^ (gapLen V t0 - 1)) * ∑ γ0 ∈ _, _) := by
                      rw [← mul_assoc, hpow_eq]
                _ ≤ (J₀ : ℝ) ^ (gapLen V t0) * (Lch t0 * |x₀ - y₀|) := mul_le_mul_of_nonneg_left h2 (by positivity)
            calc (J₀ : ℝ) * (Lc * |x₀ - y₀| * ∑ γ0 ∈ _, _ + Mc * ∑ γ0 ∈ _, _)
                = Lc * |x₀ - y₀| * ((J₀ : ℝ) * ∑ γ0 ∈ _, _) + Mc * ((J₀ : ℝ) * ∑ γ0 ∈ _, _) := by ring
              _ ≤ Lc * |x₀ - y₀| * ((J₀ : ℝ) ^ (gapLen V t0) * Mch t0) +
                    Mc * ((J₀ : ℝ) ^ (gapLen V t0) * (Lch t0 * |x₀ - y₀|)) :=
                  add_le_add (mul_le_mul_of_nonneg_left h1' (mul_nonneg hLc_nn (abs_nonneg _)))
                    (mul_le_mul_of_nonneg_left h2' hMc_nn)
              _ = _ := by ring
          · have hg0 : gapLen V t0 = 0 := Nat.eq_zero_of_not_pos hpos
            have hzero_f0 : ∀ γ0, f0 γ0 = Lc * |x₀ - y₀| := fun γ0 => by simp only [f0, dif_neg hpos]
            simp_rw [hzero_f0]
            have hcard1 : (Finset.univ : Finset (Fin (gapLen V t0) → Fin J₀)).card = 1 := by
              simp [hg0]
            rw [Finset.sum_const, hcard1, one_smul]
            simp only [hg0, pow_zero, one_mul, lt_irrefl, ↓reduceIte, mul_one, mul_zero, add_zero]
            exact le_rfl
        -- Reindex the full sum via `splitLabelsEquiv V h0`, factor out `∑ γ0, f0 γ0`, and bound the remaining gaps!
        have hbij_lip : (∑ γ ∈ Sγ,
              (∏ s : Fin V.card,
                if hpos : 0 < gapLen V s then
                  if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                else 1) *
              (J₀ : ℝ) ^ (V.card - 1) *
              (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
              ∫ ys, ∏ s ∈ Finset.univ.erase s0,
                coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                (if 0 < gapLen V (finCycPrev s) then
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                else 1) ∂μ') =
            (J₀ : ℝ) ^ (V.card - 1) * (∑ γ0 : Fin (gapLen V t0) → Fin J₀, f0 γ0) *
            ∑ β ∈ Sβ, ∫ ys : Fin (V.card - 1) → ℝ,
              ∏ s ∈ Finset.univ.erase s0,
                coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s) *
                (if hpos : 0 < gapLen V (finCycPrev s) then
                  (J₀ : ℝ) * ∑ γs ∈ Finset.univ.filter
                    (fun γs : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γs ⟨0, hpos⟩ = β s),
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
                else 1) ∂μ' := by
          have hbi : (∑ γ ∈ Sγ,
                (∏ s : Fin V.card,
                  if hpos : 0 < gapLen V s then
                    if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                  else 1) *
                (J₀ : ℝ) ^ (V.card - 1) *
                (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) *
                ∫ ys, ∏ s ∈ Finset.univ.erase s0,
                  coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                  (if 0 < gapLen V (finCycPrev s) then
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                  else 1) ∂μ') =
              ∑ p ∈ Sβ ×ˢ (Finset.univ : Finset (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀)),
                (J₀ : ℝ) ^ (V.card - 1) * f0 (p.2 t0) *
                ∫ ys, restProdAbs p.1 p.2 ys ∂μ' := by
            refine Finset.sum_bij (fun γ _ => e γ) ?_ ?_ ?_ ?_
            · intro γ hγ
              rw [Finset.mem_product, Finset.mem_filter]
              refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
              dsimp [e, splitLabelsEquiv]; rw [outerBlockLabels_zero V h0]
              exact (Finset.mem_filter.mp hγ).2
            · intro a _ b _ hab; exact e.injective hab
            · intro p hp
              refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
              rw [Finset.mem_product, Finset.mem_filter] at hp
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have h1 : outerBlockLabels V (e.symm p) s0 = (e (e.symm p)).1 s0 := rfl
              rw [outerBlockLabels_zero V h0, e.apply_symm_apply] at h1
              rw [h1]; exact hp.1.2
            · intro γ hγ
              have hγ0 : γ ⟨0, Nat.succ_pos k'⟩ = α := (Finset.mem_filter.mp hγ).2
              dsimp only [e, splitLabelsEquiv]
              have hcyc : (∏ s : Fin V.card,
                    if hpos : 0 < gapLen V s then
                      if γ (gapLeftIdx V s hpos) = γ (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                    else 1) =
                  (if hpos : 0 < gapLen V t0 then
                    if gapSubword V γ t0 ⟨0, hpos⟩ = α then (J₀ : ℝ) else 0 else 1) *
                  ∏ s ∈ Finset.univ.erase s0,
                    if hpos : 0 < gapLen V (finCycPrev s) then
                      if gapSubword V γ (finCycPrev s) ⟨0, hpos⟩ = outerBlockLabels V γ s then (J₀ : ℝ) else 0
                    else 1 := by
                rw [← Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun _ => rfl,
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
                dsimp only [finCycEquiv, Equiv.coe_fn_symm_mk, t0]
                congr 1
                · by_cases hpos : 0 < gapLen V (finCycPrev s0)
                  · simp only [dif_pos hpos, gapSubword_zero V γ (finCycPrev s0) hpos,
                      gapRightIdx_eq_outerIdx_finCycNext V h0 (finCycPrev s0), finCycNext_finCycPrev s0,
                      s0, outerIdx_zero_eq_zero V h0, hγ0]
                  · simp only [dif_neg hpos]
                · refine Finset.prod_congr rfl fun s _ => ?_
                  by_cases hpos : 0 < gapLen V (finCycPrev s)
                  · simp only [dif_pos hpos, gapSubword_zero V γ (finCycPrev s) hpos,
                      gapRightIdx_eq_outerIdx_finCycNext V h0 (finCycPrev s), finCycNext_finCycPrev s]
                    rfl
                  · simp only [dif_neg hpos]
              have hf0_eq : (if hpos : 0 < gapLen V t0 then
                    if gapSubword V γ t0 ⟨0, hpos⟩ = α then (J₀ : ℝ) else 0 else 1) *
                  (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|) = f0 (gapSubword V γ t0) := by
                dsimp only [f0, H0]
                split_ifs <;> simp
              rw [hcyc]
              calc _ = (J₀ : ℝ) ^ (V.card - 1) *
                    ((if hpos : 0 < gapLen V t0 then if gapSubword V γ t0 ⟨0, hpos⟩ = α then (J₀ : ℝ) else 0 else 1) *
                      (Lc * |x₀ - y₀| * |H0 γ x₀| + Mc * |H0 γ x₀ - H0 γ y₀|)) *
                    ((∏ s ∈ Finset.univ.erase s0,
                      if hpos : 0 < gapLen V (finCycPrev s) then
                        if gapSubword V γ (finCycPrev s) ⟨0, hpos⟩ = outerBlockLabels V γ s then (J₀ : ℝ) else 0
                      else 1) *
                    ∫ ys, ∏ s ∈ Finset.univ.erase s0,
                      coarseCellInd hl hJ₀ (γ (outerIdx V s)) (xsFn x₀ ys s) *
                      (if 0 < gapLen V (finCycPrev s) then
                        |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V γ (finCycPrev s)) (xsFn x₀ ys s)|
                      else 1) ∂μ') := by ring
                _ = (J₀ : ℝ) ^ (V.card - 1) * f0 (gapSubword V γ t0) *
                      ∫ ys, restProdAbs (outerBlockLabels V γ) (fun s => gapSubword V γ s) ys ∂μ' := by
                    rw [hf0_eq, ← integral_const_mul]
                    congr 1
                    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
                    dsimp only [restProdAbs, outerBlockLabels]
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun s _ => by split_ifs <;> ring
          rw [hbi, Finset.sum_product, mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          -- Split `γs : ∀ s, Fin (gapLen V s) → Fin J₀` into `(γs t0, γs_rest)`!
          let eSplit : (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀) ≃
              (Fin (gapLen V t0) → Fin J₀) ×
                (∀ s : {s : Fin V.card // s ≠ s0}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀) :=
            { toFun := fun γs => (γs t0, fun s => γs (finCycPrev s.1))
              invFun := fun p s =>
                if hs : s = t0 then cast (by rw [hs]) p.1
                else
                  have hne : finCycNext s ≠ s0 := fun h => hs (by rw [← finCycPrev_finCycNext s, h])
                  cast (by rw [finCycPrev_finCycNext]) (p.2 ⟨finCycNext s, hne⟩)
              left_inv := fun γs => by
                funext s; dsimp only
                by_cases hs : s = t0
                · subst hs; simp
                · rw [dif_neg hs]
                  have hc : ∀ (a b : Fin V.card) (hab : a = b), cast (by rw [hab]) (γs a) = γs b :=
                    fun a b hab => by subst hab; rfl
                  exact hc _ _ (finCycPrev_finCycNext s)
              right_inv := fun ⟨g0, gr⟩ => by
                refine Prod.ext (by dsimp only; rw [dif_pos rfl]; rfl) ?_
                funext ⟨s, hs⟩
                have hne : finCycPrev s ≠ t0 := fun h => hs (by rw [← finCycNext_finCycPrev s, h, finCycNext_finCycPrev])
                dsimp only; rw [dif_neg hne]
                have hcast : ∀ (u v : {x : Fin V.card // x ≠ s0}) (huv : u = v),
                    cast (by rw [huv]) (gr u) = gr v := fun u v huv => by subst huv; rfl
                have hsub : (⟨finCycNext (finCycPrev s), fun h => hne (by rw [← finCycPrev_finCycNext (finCycPrev s), h])⟩ : {x : Fin V.card // x ≠ s0}) = ⟨s, hs⟩ :=
                  Subtype.ext (finCycNext_finCycPrev s)
                simpa using hcast _ _ hsub }
          rw [← eSplit.symm.sum_comp (fun γs => (J₀ : ℝ) ^ (V.card - 1) * f0 (γs t0) * ∫ ys, restProdAbs β γs ys ∂μ'),
            Fintype.sum_prod_type]
          have hdep : ∀ (g0 : Fin (gapLen V t0) → Fin J₀)
              (gr : ∀ s : {s : Fin V.card // s ≠ s0}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
              restProdAbs β (eSplit.symm (g0, gr)) = fun ys =>
                ∏ s : {s : Fin V.card // s ≠ s0},
                  coarseCellInd hl hJ₀ (β s.1) (xsFn x₀ ys s.1) *
                  (if hpos : 0 < gapLen V (finCycPrev s.1) then
                    (if gr s ⟨0, hpos⟩ = β s.1 then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) (gr s) (xsFn x₀ ys s.1)|
                  else 1) := by
            intro g0 gr; funext ys; dsimp only [restProdAbs]
            refine Finset.prod_bij (fun s hs => ⟨s, Finset.ne_of_mem_erase hs⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
              (fun s hs => ?_)
            have h1 : (eSplit.symm (g0, gr)) (finCycPrev s) = gr ⟨s, Finset.ne_of_mem_erase hs⟩ := by
              have h2 := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (g0, gr))) ⟨s, Finset.ne_of_mem_erase hs⟩
              exact h2
            rw [h1]
          have hf0_out : ∀ (g0 : Fin (gapLen V t0) → Fin J₀),
              (eSplit.symm (g0, fun s => fun _ => ⟨0, hJ₀⟩)) t0 = g0 := fun g0 => by simp [eSplit]
          simp_rw [hdep, show ∀ g0 gr, (eSplit.symm (g0, gr)) t0 = g0 from fun g0 gr => by simp [eSplit],
            ← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
          congr 1; congr 1
          -- Push `∑ gr` inside `∫ ys`!
          have hint_gr : ∀ gr : (∀ s : {s : Fin V.card // s ≠ s0}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
              Integrable (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s : {s : Fin V.card // s ≠ s0},
                  coarseCellInd hl hJ₀ (β s.1) (xsFn x₀ ys s.1) *
                  (if hpos : 0 < gapLen V (finCycPrev s.1) then
                    (if gr s ⟨0, hpos⟩ = β s.1 then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) (gr s) (xsFn x₀ ys s.1)|
                  else 1)) μ' := by
            intro gr
            have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s : {s : Fin V.card // s ≠ s0},
                  coarseCellInd hl hJ₀ (β s.1) (xsFn x₀ ys s.1) *
                  (if hpos : 0 < gapLen V (finCycPrev s.1) then
                    (if gr s ⟨0, hpos⟩ = β s.1 then (J₀ : ℝ) else 0) *
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) (gr s) (xsFn x₀ ys s.1)|
                  else 1)) μ' := by
              refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_
              have hcoord_m : Measurable (fun ys : Fin (V.card - 1) → ℝ => xsFn x₀ ys s.1) := by
                dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _
              have h1m := ((coarseCellInd_measurable hl hJ₀ (β s.1)).comp hcoord_m).aestronglyMeasurable (μ := μ')
              have h2m : AEStronglyMeasurable (fun ys => if hpos : 0 < gapLen V (finCycPrev s.1) then
                  (if gr s ⟨0, hpos⟩ = β s.1 then (J₀ : ℝ) else 0) *
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) (gr s) (xsFn x₀ ys s.1)| else 1) μ' := by
                by_cases hpos : 0 < gapLen V (finCycPrev s.1)
                · simp only [dif_pos hpos]
                  refine aestronglyMeasurable_const.mul ?_
                  have hcs := (hch_spec (finCycPrev s.1) hpos hJ₀).1 (gr s)
                  have hco' : ContinuousOn (fun ys =>
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) (gr s) (xsFn x₀ ys s.1)|) Kpi :=
                    (hcs.comp (by dsimp only [xsFn]; split_ifs; exact continuousOn_const; exact (continuous_apply _).continuousOn)
                      (fun ys hys => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _))).abs
                  have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                  exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco'.aestronglyMeasurable hms)).congr
                    ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                · simp only [dif_neg hpos]; exact aestronglyMeasurable_const
              exact h1m.mul h2m
            refine (integrable_const (∏ s : {s : Fin V.card // s ≠ s0}, if 0 < gapLen V (finCycPrev s.1) then
                (J₀ : ℝ) * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s.1) - 1) * Mch (finCycPrev s.1)) else 1)).mono'
              hpm ?_
            filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
            have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun s _ =>
              mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1 (by split_ifs <;> positivity))]
            refine Finset.prod_le_prod (fun s _ =>
              mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1 (by split_ifs <;> positivity)) fun s _ => ?_
            exact (mul_le_mul (coarseCellInd_bounds hl hJ₀ _ _).2
              (by split_ifs with hpos heq; exact mul_le_mul_of_nonneg_left ((hch_spec (finCycPrev s.1) hpos hJ₀).2.1 _ _ (hxsI s.1)) hJ₀pos.le; rw [zero_mul]; exact mul_nonneg hJ₀pos.le (mul_nonneg (by positivity) (hMch_nn _)); exact le_rfl)
              (by split_ifs <;> positivity) zero_le_one).trans_eq (one_mul _)
          rw [← integral_finset_sum Finset.univ (fun gr _ => hint_gr gr)]
          refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
          dsimp only
          rw [(Fintype.prod_sum (fun (s : {s : Fin V.card // s ≠ s0}) (γ : Fin (gapLen V (finCycPrev s.1)) → Fin J₀) =>
            coarseCellInd hl hJ₀ (β s.1) (xsFn x₀ ys s.1) *
              (if hpos : 0 < gapLen V (finCycPrev s.1) then
                (if γ ⟨0, hpos⟩ = β s.1 then (J₀ : ℝ) else 0) *
                |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s.1)) γ (xsFn x₀ ys s.1)|
              else 1))).symm]
          refine Finset.prod_bij (fun s _ => s.1) (fun s _ => Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun s hs => ⟨⟨s, Finset.ne_of_mem_erase hs⟩, Finset.mem_univ _, rfl⟩)
            fun s _ => ?_
          rw [← Finset.mul_sum]; congr 1
          split_ifs with hpos
          · rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> ring
          · simp [Fintype.card_fun, Fintype.card_fin, Nat.eq_zero_of_not_pos hpos]
        rw [hbij_lip]
        -- Bound each `β`-integral by `J₀^{∑_{s ≠ t0} gapLen V s} * (∏_{s ≠ t0} Mch s) * J₀^{-(V.card - 1)}`!
        let C_rest : ℝ := (J₀ : ℝ) ^ (∑ s ∈ Finset.univ.erase t0, gapLen V s) *
          ∏ s ∈ Finset.univ.erase t0, if 0 < gapLen V s then Mch s else 1
        have hC_rest_nn : 0 ≤ C_rest := mul_nonneg (by positivity)
          (Finset.prod_nonneg fun s _ => by split_ifs; exact hMch_nn s; exact zero_le_one)
        have hC_rest_eq : C_rest = ∏ s ∈ Finset.univ.erase s0,
            if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) else 1 := by
          dsimp [C_rest]
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun s _ => finCycNext s)
            (fun s hs => Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hs (by dsimp only at h; rw [← finCycPrev_finCycNext s, h]), Finset.mem_univ _⟩)
            (fun a _ b _ hab => by dsimp only at hab; rw [← finCycPrev_finCycNext a, ← finCycPrev_finCycNext b, hab])
            (fun s hs => ⟨finCycPrev s, Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hs (by rw [← finCycNext_finCycPrev s, h, finCycNext_finCycPrev]), Finset.mem_univ _⟩, finCycNext_finCycPrev s⟩)
            fun s _ => by rw [finCycPrev_finCycNext s]; split_ifs with hpos; rfl; rw [Nat.eq_zero_of_not_pos hpos, pow_zero, mul_one]
        have hbeta_rest_le : ∀ β ∈ Sβ,
            (∫ ys : Fin (V.card - 1) → ℝ,
              ∏ s ∈ Finset.univ.erase s0,
                coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s) *
                (if hpos : 0 < gapLen V (finCycPrev s) then
                  (J₀ : ℝ) * ∑ γs ∈ Finset.univ.filter
                    (fun γs : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γs ⟨0, hpos⟩ = β s),
                    |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
                else 1) ∂μ') ≤ C_rest * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) := by
          intro β _
          have hprod_ind_int : ∫ ys : Fin (V.card - 1) → ℝ,
              (∏ s ∈ Finset.univ.erase s0, coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) ∂μ' =
              (J₀ : ℝ)⁻¹ ^ (V.card - 1) := by
            have hrew : (fun ys : Fin (V.card - 1) → ℝ =>
                ∏ s ∈ Finset.univ.erase s0, coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) =
                fun ys => ∏ t : Fin (V.card - 1), coarseCellInd hl hJ₀ (β ⟨t.val + 1, by have := t.isLt; omega⟩) (ys t) := by
              funext ys
              refine Finset.prod_bij (fun s hs => ⟨s.val - 1, by have := s.isLt; have hne : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h); omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb hab => by
                  have ha0 : a.val ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
                  have hb0 : b.val ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
                  have hv := congrArg Fin.val hab; dsimp only at hv; exact Fin.ext (by omega))
                (fun t _ => ⟨⟨t.val + 1, by have := t.isLt; omega⟩,
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [s0] at this; omega, Finset.mem_univ _⟩,
                  Fin.ext (by simp)⟩)
                (fun s hs => by
                  have hs0 : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
                  simp only [xsFn, dif_neg hs0]; congr 2; exact Fin.ext (by dsimp only; omega))
            rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod]
            dsimp only [μ]
            simp_rw [integral_coarseCellInd hl hJ₀]; simp
          have hint_up : Integrable (fun ys : Fin (V.card - 1) → ℝ =>
              C_rest * ∏ s ∈ Finset.univ.erase s0, coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) μ' := by
            have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                C_rest * ∏ s ∈ Finset.univ.erase s0, coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s)) μ' :=
              aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod _ fun s _ =>
                ((coarseCellInd_measurable hl hJ₀ _).comp (by dsimp only [xsFn]; split_ifs; exact measurable_const; exact measurable_pi_apply _)).aestronglyMeasurable)
            refine (integrable_const C_rest).mono' hpm (Eventually.of_forall fun ys => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC_rest_nn (Finset.prod_nonneg fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1))]
            exact mul_le_of_le_one_right hC_rest_nn
              (Finset.prod_le_one (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1) (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).2))
          calc ∫ ys, _ ∂μ'
              ≤ ∫ ys, C_rest * ∏ s ∈ Finset.univ.erase s0, coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s) ∂μ' := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun ys => Finset.prod_nonneg fun s _ =>
                    mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1
                      (by split_ifs; exact mul_nonneg hJ₀pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _); exact zero_le_one))
                  hint_up ?_
                filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
                have hxsI : ∀ s : Fin V.card, xsFn x₀ ys s ∈ I := fun s => by dsimp only [xsFn]; split_ifs; exact hx₀; exact hys _ (Set.mem_univ _)
                rw [hC_rest_eq, ← Finset.prod_mul_distrib]
                refine Finset.prod_le_prod (fun s _ =>
                    mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1
                      (by split_ifs; exact mul_nonneg hJ₀pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _); exact zero_le_one))
                  fun s _ => ?_
                rw [mul_comm (if 0 < gapLen V (finCycPrev s) then _ else 1)]
                refine mul_le_mul_of_nonneg_left ?_ (coarseCellInd_bounds hl hJ₀ _ _).1
                split_ifs with hpos
                · have hih_s := (hch_spec (finCycPrev s) hpos hJ₀).2.2.1 (β s) (xsFn x₀ ys s) (hxsI s)
                  have hpow_eq : (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * ((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) = (J₀ : ℝ) :=
                    pow_mul_inv_pow_pred hJ₀pos.ne' hpos
                  calc (J₀ : ℝ) * ∑ γs ∈ _, _
                      = (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * (((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) * ∑ γs ∈ _, _) := by
                          rw [← mul_assoc, hpow_eq]
                    _ ≤ (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) :=
                          mul_le_mul_of_nonneg_left hih_s (by positivity)
                · exact le_rfl
            _ = C_rest * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) := by
                rw [integral_const_mul, hprod_ind_int]
        have hSβ_card : Sβ.card = J₀ ^ (V.card - 1) := by
          let eβ : (Fin (V.card - 1) → Fin J₀) ≃ {β : Fin V.card → Fin J₀ // β s0 = α} :=
            { toFun := fun g => ⟨fun s => if hs : s.val = 0 then α else g ⟨s.val - 1, by have := s.isLt; omega⟩, by simp [s0]⟩
              invFun := fun f t => f.1 ⟨t.val + 1, by have := t.isLt; omega⟩
              left_inv := fun g => by funext t; simp
              right_inv := fun f => Subtype.ext (by
                funext s; by_cases hs : s.val = 0
                · simp only [dif_pos hs]; have hs_eq : s = s0 := Fin.ext hs; rw [hs_eq, f.2]
                · simp only [dif_neg hs]; exact congrArg f.1 (Fin.ext (by dsimp only; omega))) }
          have h1 := Fintype.card_congr eβ
          simp only [Fintype.card_fun, Fintype.card_fin] at h1
          have h2 : Fintype.card {β : Fin V.card → Fin J₀ // β s0 = α} = Sβ.card := Fintype.card_subtype _
          omega
        have hf0_nn : 0 ≤ ∑ γ0 : Fin (gapLen V t0) → Fin J₀, f0 γ0 :=
          Finset.sum_nonneg fun γ0 _ => by dsimp [f0]; split_ifs <;> positivity
        have hsum_rest_nn : 0 ≤ ∑ β ∈ Sβ, ∫ ys : Fin (V.card - 1) → ℝ,
            ∏ s ∈ Finset.univ.erase s0,
              coarseCellInd hl hJ₀ (β s) (xsFn x₀ ys s) *
              (if hpos : 0 < gapLen V (finCycPrev s) then
                (J₀ : ℝ) * ∑ γs ∈ Finset.univ.filter
                  (fun γs : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γs ⟨0, hpos⟩ = β s),
                  |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γs (xsFn x₀ ys s)|
              else 1) ∂μ' :=
          Finset.sum_nonneg fun β _ => integral_nonneg fun ys => Finset.prod_nonneg fun s _ =>
            mul_nonneg (coarseCellInd_bounds hl hJ₀ _ _).1
              (by split_ifs; exact mul_nonneg hJ₀pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _); exact zero_le_one)
        have hgap_split : gapLen V t0 + ∑ s ∈ Finset.univ.erase t0, gapLen V s = ∑ s : Fin V.card, gapLen V s :=
          Finset.add_sum_erase Finset.univ (fun s => gapLen V s) (Finset.mem_univ t0)
        have hcanc1 : (J₀ : ℝ) ^ (V.card - 1) * ((J₀ : ℝ)⁻¹ ^ (V.card - 1)) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hJ₀pos.ne', one_pow]
        have hcanc2 : ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) *
            ((J₀ : ℝ) ^ (gapLen V t0) * (J₀ : ℝ) ^ (∑ s ∈ Finset.univ.erase t0, gapLen V s))) = 1 := by
          rw [← pow_add, hgap_split, ← pow_add, hpow_sum, ← mul_pow, inv_mul_cancel₀ hJ₀pos.ne', one_pow]
        calc ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) * (∑ γ0, f0 γ0) * ∑ β ∈ Sβ, _)
            ≤ ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) *
                ((J₀ : ℝ) ^ (gapLen V t0) *
                  (Lc * (if 0 < gapLen V t0 then Mch t0 else 1) + Mc * (if 0 < gapLen V t0 then Lch t0 else 0)) *
                  |x₀ - y₀|) *
                ((J₀ : ℝ) ^ (V.card - 1) * (C_rest * ((J₀ : ℝ)⁻¹ ^ (V.card - 1))))) := by
              have hcoef_nn : 0 ≤ (J₀ : ℝ) ^ (V.card - 1) *
                  ((J₀ : ℝ) ^ (gapLen V t0) *
                    (Lc * (if 0 < gapLen V t0 then Mch t0 else 1) + Mc * (if 0 < gapLen V t0 then Lch t0 else 0)) *
                    |x₀ - y₀|) :=
                mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
                  (add_nonneg (mul_nonneg hLc_nn (by split_ifs; exact hMch_nn t0; exact zero_le_one))
                    (mul_nonneg hMc_nn (by split_ifs; exact hLch_nn t0; exact le_rfl)))) (abs_nonneg _))
              refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hf0_sum (by positivity))
                ((Finset.sum_le_sum hbeta_rest_le).trans_eq (by rw [Finset.sum_const, hSβ_card, nsmul_eq_mul, Nat.cast_pow]))
                hsum_rest_nn hcoef_nn) (by positivity)
          _ = L_tot * |x₀ - y₀| := by
              dsimp only [C_rest, L_tot]
              calc _ = (((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) *
                        ((J₀ : ℝ) ^ (gapLen V t0) * (J₀ : ℝ) ^ (∑ s ∈ Finset.univ.erase t0, gapLen V s)))) *
                      ((J₀ : ℝ) ^ (V.card - 1) * ((J₀ : ℝ)⁻¹ ^ (V.card - 1))) *
                      (((Lc * (if 0 < gapLen V t0 then Mch t0 else 1) + Mc * (if 0 < gapLen V t0 then Lch t0 else 0)) *
                        ∏ s ∈ Finset.univ.erase t0, if 0 < gapLen V s then Mch s else 1) * |x₀ - y₀|) := by ring
                _ = _ := by rw [hcanc1, hcanc2]; ring
      exact ⟨hcont, hpt_bd, hslice_bd, hslice_lip⟩

/-! #### Section 3B: `O(d₀²)` Cell-Covariance Telescoping and Strong Induction on `k ≥ 1` -/

/-- Multi-dimensional conditional cell expectation `E_{X ∼ P_β}[F(X)]`. -/
def cellPiAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {m : ℕ}
    (β : Fin m → Fin J₀) (F : (Fin m → ℝ) → ℝ) : ℝ :=
  (J₀ : ℝ) ^ m * ∫ xs : Fin m → ℝ,
    (∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s)) * F xs
    ∂(Measure.pi fun _ : Fin m => (qLaw hl : Measure ℝ))

theorem cellPiAvg_prod_eq {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {m : ℕ}
    (β : Fin m → Fin J₀) (H : Fin m → ℝ → ℝ) :
    cellPiAvg hl hJ₀ β (fun xs => ∏ s : Fin m, H s (xs s)) =
      ∏ s : Fin m, cellProbAvg hl hJ₀ (β s) (H s) := by
  unfold cellPiAvg cellProbAvg
  simp_rw [← Finset.prod_mul_distrib]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin m => (qLaw hl : Measure ℝ))
      (f := fun s x => coarseCellInd hl hJ₀ (β s) x * H s x),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cellPiAvg_abs_le_prod {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {m : ℕ}
    (β : Fin m → Fin J₀) (F : (Fin m → ℝ) → ℝ) (H : Fin m → ℝ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hH_m : ∀ s : Fin m, AEStronglyMeasurable (H s) (qLaw hl : Measure ℝ))
    (hH_bd : ∀ s : Fin m, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ coarseCellSet hl hJ₀ (β s), |H s x| ≤ B)
    (hF_le : ∀ xs : Fin m → ℝ, (∀ s : Fin m, xs s ∈ coarseCellSet hl hJ₀ (β s)) →
      |F xs| ≤ M * ∏ s : Fin m, |H s (xs s)|) :
    |cellPiAvg hl hJ₀ β F| ≤ M * ∏ s : Fin m, cellProbAvg hl hJ₀ (β s) (fun x => |H s x|) := by
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let μpi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => μ
  have hprob : IsProbabilityMeasure μpi := inferInstance
  choose B hB_nn hB_le using hH_bd
  unfold cellPiAvg
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (J₀ : ℝ) ^ m)]
  have hG_int : Integrable (fun xs : Fin m → ℝ =>
      M * ∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s) * |H s (xs s)|) μpi := by
    have hpm : AEStronglyMeasurable (fun xs : Fin m → ℝ =>
        M * ∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s) * |H s (xs s)|) μpi := by
      refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => ?_)
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m => μ) s
      have h1 := ((coarseCellInd_measurable hl hJ₀ (β s)).comp
        (measurable_pi_apply s : Measurable fun xs : Fin m → ℝ => xs s)).aestronglyMeasurable (μ := μpi)
      have h2 := ((hH_m s).comp_measurePreserving hmp).norm
      exact h1.mul h2
    refine (integrable_const (M * ∏ s : Fin m, B s)).mono' hpm (Eventually.of_forall fun xs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (Finset.prod_nonneg fun s _ =>
      mul_nonneg (coarseCellInd_bounds hl hJ₀ (β s) (xs s)).1 (abs_nonneg _)))]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun s _ =>
      mul_nonneg (coarseCellInd_bounds hl hJ₀ (β s) (xs s)).1 (abs_nonneg _)) fun s _ => ?_) hM
    unfold coarseCellInd Set.indicator
    by_cases hxs : xs s ∈ coarseCellSet hl hJ₀ (β s)
    · simp only [hxs, ↓reduceIte, one_mul]; exact hB_le s (xs s) hxs
    · simp [hxs, hB_nn s]
  have hint_le : |∫ xs : Fin m → ℝ, (∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s)) * F xs ∂μpi| ≤
      ∫ xs : Fin m → ℝ, M * ∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s) * |H s (xs s)| ∂μpi := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hG_int (Eventually.of_forall fun xs => ?_))
    dsimp only
    by_cases hall : ∀ s : Fin m, xs s ∈ coarseCellSet hl hJ₀ (β s)
    · have hind1 : (∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s)) = 1 :=
        Finset.prod_eq_one fun s _ => by unfold coarseCellInd Set.indicator; simp [hall s]
      rw [hind1, one_mul]
      refine (hF_le xs hall).trans_eq ?_
      congr 1; refine Finset.prod_congr rfl fun s _ => ?_
      unfold coarseCellInd Set.indicator; simp [hall s]
    · push_neg at hall
      obtain ⟨s₀, hs₀⟩ := hall
      have hind0 : (∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (by unfold coarseCellInd Set.indicator; simp [hs₀])
      rw [hind0, zero_mul, abs_zero]
      exact mul_nonneg hM (Finset.prod_nonneg fun s _ =>
        mul_nonneg (coarseCellInd_bounds hl hJ₀ (β s) (xs s)).1 (abs_nonneg _))
  calc (J₀ : ℝ) ^ m * |∫ xs : Fin m → ℝ, (∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s)) * F xs ∂μpi|
      ≤ (J₀ : ℝ) ^ m * ∫ xs : Fin m → ℝ, M * ∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s) * |H s (xs s)| ∂μpi :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M * ((J₀ : ℝ) ^ m * ∫ xs : Fin m → ℝ, ∏ s : Fin m, coarseCellInd hl hJ₀ (β s) (xs s) * |H s (xs s)| ∂μpi) := by
        rw [integral_const_mul]; ring
    _ = M * ∏ s : Fin m, cellProbAvg hl hJ₀ (β s) (fun x => |H s x|) := by
        congr 1
        unfold cellProbAvg
        rw [MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : Fin m => μ)
            (f := fun s x => coarseCellInd hl hJ₀ (β s) x * |H s x|),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact coordinate split of `cellPiAvg` at ANY coordinate `r : Fin (n + 1)` via `piFinSuccAbove`! -/
theorem cellPiAvg_eq_cellProbAvg_insertNth {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {n : ℕ}
    (r : Fin (n + 1)) (β : Fin (n + 1) → Fin J₀) (F : (Fin (n + 1) → ℝ) → ℝ)
    (hF_int : Integrable (fun xs : Fin (n + 1) → ℝ =>
      (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (xs s)) * F xs)
      (Measure.pi fun _ : Fin (n + 1) => (qLaw hl : Measure ℝ))) :
    cellPiAvg hl hJ₀ β F =
      cellProbAvg hl hJ₀ (β r) (fun xr =>
        cellPiAvg hl hJ₀ (fun j : Fin n => β (r.succAbove j)) (fun ys => F (r.insertNth xr ys))) := by
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) r
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) r
  have hcomp_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (e.symm p s)) * F (e.symm p))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    hmp.symm.integrable_comp_of_integrable hF_int
  unfold cellPiAvg cellProbAvg
  have h1 : (∫ xs : Fin (n + 1) → ℝ, (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (xs s)) * F xs
      ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫ xr : ℝ, ∫ ys : Fin n → ℝ,
        (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (r.insertNth (α := fun _ => ℝ) xr ys s)) *
          F (r.insertNth (α := fun _ => ℝ) xr ys)
      ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
    rw [← hmp.symm.integral_comp' (fun xs => (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (xs s)) * F xs),
      MeasureTheory.integral_prod _ hcomp_int]
    rfl
  rw [h1, pow_succ', mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun xr => ?_)
  have hsplit : ∀ ys : Fin n → ℝ,
      (∏ s : Fin (n + 1), coarseCellInd hl hJ₀ (β s) (r.insertNth (α := fun _ => ℝ) xr ys s)) =
        coarseCellInd hl hJ₀ (β r) xr *
        ∏ j : Fin n, coarseCellInd hl hJ₀ (β (r.succAbove j)) (ys j) := by
    intro ys
    rw [Fin.prod_univ_succAbove _ r, Fin.insertNth_apply_same]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.insertNth_apply_succAbove]
  simp_rw [hsplit, mul_assoc, integral_const_mul]
  ring

/-- `nativeCactusCellArray` at a node `.node V h0 children` equals the equality-indicator product times
`cellPiAvg` of `nativeQCumulantDensity * ∏_s H_s(x_s)`. -/
theorem nativeCactusCellArray_eq_cellPiAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k' : ℕ} (V : Finset (Fin (k' + 1))) (h0 : (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (αs : Fin (k' + 1) → Fin J₀) :
    nativeCactusCellArray hl hJ₀ (.node V h0 children) αs =
      (((∏ s : Fin V.card,
          if hpos : 0 < gapLen V s then
            if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
          else 1) *
        cellPiAvg hl hJ₀ (outerBlockLabels V αs) (fun xs =>
          nativeQCumulantDensity hl xs *
            ∏ s : Fin V.card,
              if 0 < gapLen V (finCycPrev s) then
                nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
              else 1)) : ℂ) := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hm : V.card = (V.card - 1) + 1 := (Nat.sub_add_cancel hr).symm
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  rw [nativeCactusCellArray_eq_cellProbAvg hl hJ₀ (Nat.succ_pos k') (.node V h0 children) αs]
  norm_cast
  unfold cellProbAvg
  simp only [nativeCactusSmoothFn]
  -- Pull the equality-indicator product and `J₀^(V.card - 1)` outside the `x₀`-integral and reassemble via `piFinSuccAbove 0`!
  let eqP : ℝ := ∏ s : Fin V.card,
    if hpos : 0 < gapLen V s then
      if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
    else 1
  let F (xs : Fin V.card → ℝ) : ℝ :=
    nativeQCumulantDensity hl xs *
      ∏ s : Fin V.card,
        if 0 < gapLen V (finCycPrev s) then
          nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
        else 1
  -- Show `F` is bounded and a.e.-strongly-measurable, hence `(∏ ind) * F` is integrable on `Measure.pi`!
  have hF_int : Integrable (fun xs : Fin V.card → ℝ =>
      (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs)
      (Measure.pi fun _ : Fin V.card => μ) := by
    have hch_bd : ∀ s : Fin V.card, ∃ Ms : ℝ, 0 ≤ Ms ∧
        ContinuousOn (fun x => if 0 < gapLen V (finCycPrev s) then
          nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) x else 1) I ∧
        ∀ x ∈ I, |if 0 < gapLen V (finCycPrev s) then
          nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) x else 1| ≤ Ms := by
      intro s
      by_cases hpos : 0 < gapLen V (finCycPrev s)
      · obtain ⟨M, _, hM, _, hspec⟩ := nativeCactusSmoothFn_slice_bounds hl hpos (children (finCycPrev s))
        refine ⟨(J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * M, by positivity, ?_, ?_⟩
        · simpa only [if_pos hpos] using (hspec hJ₀).1 (gapSubword V αs (finCycPrev s))
        · intro x hx; simpa only [if_pos hpos] using (hspec hJ₀).2.1 (gapSubword V αs (finCycPrev s)) x hx
      · exact ⟨1, zero_le_one, by simp only [if_neg hpos]; exact continuousOn_const, fun _ _ => by simp [hpos]⟩
    choose Mch hMch_nn hMch_cont hMch_bd using hch_bd
    let Kpi : Set (Fin V.card → ℝ) := Set.pi Set.univ fun _ => I
    have hms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hF_cont : ContinuousOn F Kpi := by
      refine (nativeQCumulantDensity_continuousOn hl V.card).mul
        (continuousOn_finset_prod Finset.univ fun s _ =>
          (hMch_cont s).comp (continuous_apply s).continuousOn (fun xs hxs => hxs s (Set.mem_univ _)))
    have hF_aesm : AEStronglyMeasurable F (Measure.pi fun _ : Fin V.card => μ) :=
      ((aestronglyMeasurable_indicator_iff hms).mpr (hF_cont.aestronglyMeasurable hms)).congr
        ((ae_pi_mem_Icc hl V.card).mono fun xs hxs => Set.indicator_of_mem hxs _)
    have hind_aesm : AEStronglyMeasurable (fun xs : Fin V.card → ℝ =>
        ∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s))
        (Measure.pi fun _ : Fin V.card => μ) :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ =>
        ((coarseCellInd_measurable hl hJ₀ _).comp (measurable_pi_apply s)).aestronglyMeasurable
    let Mc : ℝ := (nativeQCumulant_chebRep hl V.card).norm
    have hMc_nn : 0 ≤ Mc := (nativeQCumulant_chebRep hl V.card).norm_nonneg (by linarith [chebR_gt_one hl])
    refine (integrable_const (Mc * ∏ s : Fin V.card, Mch s)).mono' (hind_aesm.mul hF_aesm) ?_
    filter_upwards [ae_pi_mem_Icc hl V.card] with xs hxs
    have hxsI : ∀ s : Fin V.card, xs s ∈ I := fun s => hxs s (Set.mem_univ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1)]
    have h1 : (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) ≤ 1 :=
      Finset.prod_le_one (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1) (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).2)
    have h2 : |F xs| ≤ Mc * ∏ s : Fin V.card, Mch s := by
      dsimp only [F]; rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul (nativeQCumulantDensity_abs_le hl hxsI)
        (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => hMch_bd s (xs s) (hxsI s))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Use `finCongr hm` + `cellPiAvg_eq_cellProbAvg_insertNth` at `0`!
  let e1 : (Fin ((V.card - 1) + 1) → ℝ) ≃ᵐ (Fin V.card → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin V.card => ℝ) (finCongr hm.symm)
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ)
      (Measure.pi fun _ : Fin V.card => μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin V.card => μ) (finCongr hm.symm)
  let e2 : (Fin ((V.card - 1) + 1) → ℝ) ≃ᵐ ℝ × (Fin (V.card - 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((V.card - 1) + 1) => ℝ) 0
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin (V.card - 1) => μ)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin ((V.card - 1) + 1) => μ) 0
  have hcomp_eq : ∀ p : ℝ × (Fin (V.card - 1) → ℝ),
      e1 (e2.symm p) = fun s : Fin V.card => if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by have := s.isLt; omega⟩ := by
    intro ⟨x₀, ys⟩; funext s
    have h1 : e1 (e2.symm (x₀, ys)) s = (e2.symm (x₀, ys)) (s.cast hm) := by
      have ht : s = (finCongr hm.symm) (s.cast hm) := by ext; simp
      conv_lhs => rw [ht]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin V.card => ℝ) (finCongr hm.symm) (e2.symm (x₀, ys)) (s.cast hm)
    rw [h1]
    change Fin.insertNth (α := fun _ => ℝ) 0 x₀ ys (s.cast hm) = _
    by_cases hs : s.val = 0
    · rw [dif_pos hs]; have hz : s.cast hm = 0 := Fin.ext hs; rw [hz, Fin.insertNth_apply_same]
    · rw [dif_neg hs]
      have hsucc : s.cast hm = Fin.succ ⟨s.val - 1, by have := s.isLt; omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc, show (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (V.card - 1)).succ =
        (0 : Fin ((V.card - 1) + 1)).succAbove ⟨s.val - 1, by have := s.isLt; omega⟩ from rfl,
        Fin.insertNth_apply_succAbove]
  have hInt_pi : (∫ xs : Fin V.card → ℝ,
        (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs
        ∂(Measure.pi fun _ : Fin V.card => μ)) =
      ∫ x₀ : ℝ, ∫ ys : Fin (V.card - 1) → ℝ,
        coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ *
        (let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
         nativeQCumulantDensity hl xs *
           ∏ s : Fin V.card,
             (if s.val = 0 then 1 else coarseCellInd hl hJ₀ (αs (outerIdx V s)) (xs s)) *
             (if 0 < gapLen V (finCycPrev s) then
               nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
             else 1)) ∂(Measure.pi fun _ : Fin (V.card - 1) => μ) ∂μ := by
    have hInt1 : (∫ xs, (∏ s, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs
        ∂(Measure.pi fun _ : Fin V.card => μ)) =
        ∫ xs, (∏ s, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (e1 xs s)) * F (e1 xs)
        ∂(Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) :=
      (hmp1.integral_comp' (fun xs => (∏ s, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs)).symm
    have hInt2 := (hmp2.symm.integral_comp' (fun xs =>
      (∏ s, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (e1 xs s)) * F (e1 xs))).symm
    have hcomp_int : Integrable (fun p : ℝ × (Fin (V.card - 1) → ℝ) =>
        (∏ s, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (e1 (e2.symm p) s)) * F (e1 (e2.symm p)))
        (μ.prod (Measure.pi fun _ : Fin (V.card - 1) => μ)) :=
      hmp2.symm.integrable_comp_of_integrable (hmp1.integrable_comp_of_integrable hF_int)
    rw [hInt1, hInt2, MeasureTheory.integral_prod _ hcomp_int]
    refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun ys => ?_)
    dsimp only
    rw [hcomp_eq (x₀, ys)]
    let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
    let s0 : Fin V.card := ⟨0, hr⟩
    have hprod_split : (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) =
        coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ *
        ∏ s : Fin V.card, if s.val = 0 then 1 else coarseCellInd hl hJ₀ (αs (outerIdx V s)) (xs s) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
      have hxs0 : xs s0 = x₀ := by simp [xs, s0]
      have hout0 : outerBlockLabels V αs s0 = αs ⟨0, Nat.succ_pos k'⟩ := outerBlockLabels_zero V h0 αs
      have hval0 : s0.val = 0 := rfl
      rw [hxs0, hout0, hval0, if_pos rfl, one_mul]
      congr 1; refine Finset.prod_congr rfl fun s hs => ?_
      have hne : s.val ≠ 0 := fun h => Finset.ne_of_mem_erase hs (Fin.ext h)
      rw [if_neg hne]; rfl
    change (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs = _
    rw [hprod_split, mul_assoc]
    congr 1; dsimp only [F]; rw [← mul_assoc, mul_comm (∏ s, _), mul_assoc, ← Finset.prod_mul_distrib]
  unfold cellPiAvg
  change (J₀ : ℝ) * ∫ x₀, coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ * (eqP * ((J₀ : ℝ) ^ (V.card - 1) * _)) ∂μ = _
  simp_rw [show ∀ x₀ y : ℝ, coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ * (eqP * ((J₀ : ℝ) ^ (V.card - 1) * y)) =
      (eqP * (J₀ : ℝ) ^ (V.card - 1)) * (coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ * y) from fun _ _ => by ring,
    integral_const_mul]
  have hInt_pi' : (∫ x₀ : ℝ, coarseCellInd hl hJ₀ (αs ⟨0, Nat.succ_pos k'⟩) x₀ *
      ∫ ys : Fin (V.card - 1) → ℝ,
        (let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by have := s.isLt; omega⟩
         nativeQCumulantDensity hl xs *
           ∏ s : Fin V.card,
             (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (αs (outerIdx V s)) (xs s)) *
             (if 0 < gapLen V (finCycPrev s) then
               nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
             else 1)) ∂(Measure.pi fun _ : Fin (V.card - 1) => μ) ∂μ) =
      ∫ xs : Fin V.card → ℝ, (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs
        ∂(Measure.pi fun _ : Fin V.card => μ) := by
    rw [hInt_pi]; refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hInt_pi']
  have hpow : (J₀ : ℝ) * (J₀ : ℝ) ^ (V.card - 1) = (J₀ : ℝ) ^ V.card := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [show (J₀ : ℝ) * (eqP * (J₀ : ℝ) ^ (V.card - 1) *
      ∫ xs : Fin V.card → ℝ, (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs
        ∂(Measure.pi fun _ : Fin V.card => μ)) =
      eqP * (((J₀ : ℝ) * (J₀ : ℝ) ^ (V.card - 1)) *
      ∫ xs : Fin V.card → ℝ, (∏ s : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs s) (xs s)) * F xs
        ∂(Measure.pi fun _ : Fin V.card => μ)) by ring, hpow]
  congr 1; dsimp only [eqP]
  refine Finset.prod_congr rfl fun s _ => by split_ifs <;> simp

/-- `treeProd` of `nativeCumulantCellAvg` and `nativeCactusCellArray` equals the SAME equality-indicator
product times `cellPiAvg (nativeQCumulantDensity) * ∏_s cellProbAvg (H_s)`! -/
theorem treeProd_native_eq_cellPiAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k' : ℕ} (V : Finset (Fin (k' + 1))) (h0 : (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (αs : Fin (k' + 1) → Fin J₀) :
    treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
      (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs =
      (((∏ s : Fin V.card,
          if hpos : 0 < gapLen V s then
            if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
          else 1) *
        (cellPiAvg hl hJ₀ (outerBlockLabels V αs) (nativeQCumulantDensity hl) *
          ∏ s : Fin V.card,
            if 0 < gapLen V (finCycPrev s) then
              cellProbAvg hl hJ₀ (outerBlockLabels V αs s)
                (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)))
            else 1)) : ℂ) := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  unfold treeProd nativeCumulantCellAvg
  rw [if_neg hr.ne']
  have hprod_eq : (∏ s : Fin V.card,
        if hpos : 0 < gapLen V s then
          normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
          nativeCactusCellArray hl hJ₀ (children s) (gapSubword V αs s)
        else 1) =
      (((∏ s : Fin V.card,
          if hpos : 0 < gapLen V s then
            if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
          else 1) *
        ∏ s : Fin V.card,
          if 0 < gapLen V (finCycPrev s) then
            cellProbAvg hl hJ₀ (outerBlockLabels V αs s)
              (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)))
          else 1) : ℂ) := by
    have hshift : (∏ s : Fin V.card,
          if 0 < gapLen V (finCycPrev s) then
            cellProbAvg hl hJ₀ (outerBlockLabels V αs s)
              (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)))
          else 1) =
        ∏ s : Fin V.card,
          if 0 < gapLen V s then
            cellProbAvg hl hJ₀ (outerBlockLabels V αs (finCycNext s))
              (nativeCactusSmoothFn hl hJ₀ (children s) (gapSubword V αs s))
          else 1 := by
      refine Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_
      change (if 0 < gapLen V (finCycPrev s) then
          cellProbAvg hl hJ₀ (outerBlockLabels V αs s)
            (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)))
        else 1) =
        if 0 < gapLen V (finCycPrev s) then
          cellProbAvg hl hJ₀ (outerBlockLabels V αs (finCycNext (finCycPrev s)))
            (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)))
        else 1
      rw [finCycNext_finCycPrev s]
    rw [hshift]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hpos : 0 < gapLen V s
    · simp only [dif_pos hpos, if_pos hpos,
        nativeCactusCellArray_eq_cellProbAvg hl hJ₀ hpos (children s) (gapSubword V αs s),
        gapSubword_zero V αs s hpos, gapRightIdx_eq_outerIdx_finCycNext V h0 s]
      unfold normEqFactor outerBlockLabels
      by_cases heq : αs (gapLeftIdx V s hpos) = αs (outerIdx V (finCycNext s))
      · simp only [heq, ↓reduceIte]; push_cast; rfl
      · simp [heq]
    · simp [hpos]
  rw [hprod_eq]
  have hcell_eq : ((J₀ : ℝ) ^ V.card * ∫ xs : Fin V.card → ℝ,
        nativeQCumulantDensity hl xs * ∏ i : Fin V.card, coarseCellInd hl hJ₀ (outerBlockLabels V αs i) (xs i)
        ∂(Measure.pi fun _ : Fin V.card => (qLaw hl : Measure ℝ))) =
      cellPiAvg hl hJ₀ (outerBlockLabels V αs) (nativeQCumulantDensity hl) := by
    unfold cellPiAvg; congr 1
    refine integral_congr_ae (Eventually.of_forall fun xs => mul_comm _ _)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hcell_eq]
  push_cast; ring

set_option maxHeartbeats 2400000 in
/-- **Core 1D cell-covariance telescoping theorem:**
For every rooted cactus node `.node V h0 children` (`k' + 1 ≥ 1`), the difference between
`nativeCactusCellArray` and its factorized `treeProd` satisfies
`supSliceL1 (nativeCactusCellArray - treeProd_native) ≤ C_T * d₀²` with `C_T` independent of `J₀`! -/
theorem nativeCactusCellArray_sub_treeProd_supSliceL1_le {lam : ℝ} (hl : 0 < lam)
    {k' : ℕ} (V : Finset (Fin (k' + 1))) (h0 : (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      supSliceL1 hJ₀ (fun αs =>
        nativeCactusCellArray hl hJ₀ (.node V h0 children) αs -
        treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
          (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs) ≤
        C * (coarseMeshDiam hl hJ₀) ^ 2 := by
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hm : V.card = (V.card - 1) + 1 := (Nat.sub_add_cancel hr).symm
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let cLipConst : ℝ := (1 + 4 / (chebR lam - 1) ^ 2) / bohrRawRadius lam
  have hcLip_nn : 0 ≤ cLipConst := by
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1; positivity
  let Mc : ℝ := (nativeQCumulant_chebRep hl V.card).norm
  have hMc_nn : 0 ≤ Mc := (nativeQCumulant_chebRep hl V.card).norm_nonneg (by linarith [chebR_gt_one hl])
  let Lc : ℝ := cLipConst * Mc
  have hLc_nn : 0 ≤ Lc := mul_nonneg hcLip_nn hMc_nn
  -- Extract uniform slice bounds `(Mch s, Lch s)` for every gap `s : Fin V.card`!
  have hch_ex : ∀ s : Fin V.card, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ (hpos : 0 < gapLen V s) {J₀ : ℕ} (hJ₀ : 0 < J₀),
        (∀ γ, ContinuousOn (nativeCactusSmoothFn hl hJ₀ (children s) γ) I) ∧
        (∀ γ, ∀ x₀ ∈ I, |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀| ≤ (J₀ : ℝ) ^ (gapLen V s - 1) * M) ∧
        (∀ α : Fin J₀, ∀ x₀ ∈ I,
          ((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) *
            ∑ γ ∈ Finset.univ.filter (fun γ : Fin (gapLen V s) → Fin J₀ => γ ⟨0, hpos⟩ = α),
              |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀| ≤ M) ∧
        (∀ α : Fin J₀, ∀ x₀ ∈ I, ∀ y₀ ∈ I,
          ((J₀ : ℝ)⁻¹ ^ (gapLen V s - 1)) *
            ∑ γ ∈ Finset.univ.filter (fun γ : Fin (gapLen V s) → Fin J₀ => γ ⟨0, hpos⟩ = α),
              |nativeCactusSmoothFn hl hJ₀ (children s) γ x₀ - nativeCactusSmoothFn hl hJ₀ (children s) γ y₀| ≤
            L * |x₀ - y₀|)) := by
    intro s
    by_cases hpos : 0 < gapLen V s
    · obtain ⟨M, L, hM, hL, hspec⟩ := nativeCactusSmoothFn_slice_bounds hl hpos (children s)
      exact ⟨M, L, hM, hL, fun _ _ hJ₀ => hspec hJ₀⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, fun h => absurd h hpos⟩
  choose Mch Lch hMch_nn hLch_nn hch_spec using hch_ex
  let C_tot : ℝ := ∑ r : Fin V.card,
    (1 / 2 : ℝ) * Lc * (if 0 < gapLen V (finCycPrev r) then Lch (finCycPrev r) else 0) *
      ∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1
  have hC_nn : 0 ≤ C_tot := Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLc_nn)
      (by split_ifs; exact hLch_nn _; exact le_rfl))
      (Finset.prod_nonneg fun s _ => by split_ifs; exact hMch_nn _; exact zero_le_one)
  refine ⟨C_tot, hC_nn, fun {J₀} hJ₀ => ?_⟩
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k' := by
    have := card_add_sum_gapLen V h0; omega
  let μ : Measure ℝ := (qLaw hl : Measure ℝ)
  let s0 : Fin V.card := ⟨0, hr⟩
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  let e := splitLabelsEquiv (J₀ := J₀) V h0
  let Sα : Finset (Fin (k' + 1) → Fin J₀) :=
    Finset.univ.filter (fun αs : Fin (k' + 1) → Fin J₀ => ∀ hk : 0 < k' + 1, αs ⟨0, hk⟩ = α₀)
  let Sβ : Finset (Fin V.card → Fin J₀) :=
    Finset.univ.filter (fun β : Fin V.card → Fin J₀ => β s0 = α₀)
  -- For fixed `β` and `γs` indexed by `s : Fin V.card` (after cyclic rotation `finCycPrev`), define the
  -- `m`-th telescoping stage `Φ m β γs` (`0 ≤ m ≤ V.card`):
  let Hfn (s : Fin V.card) (γ : Fin (gapLen V (finCycPrev s)) → Fin J₀) (x : ℝ) : ℝ :=
    if 0 < gapLen V (finCycPrev s) then nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x else 1
  let Φ (m : ℕ) (β : Fin V.card → Fin J₀) (γs : ∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀) : ℝ :=
    (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < m), cellProbAvg hl hJ₀ (β s) (Hfn s (γs s))) *
      cellPiAvg hl hJ₀ β (fun xs =>
        nativeQCumulantDensity hl xs *
          ∏ s ∈ Finset.univ.filter (fun s : Fin V.card => m ≤ s.val), Hfn s (γs s) (xs s))
  -- At `m = 0`: `Φ 0 = cellPiAvg (c * ∏_s H_s)`; at `m = V.card`: `Φ V.card = (∏_s cellProbAvg H_s) * cellPiAvg c`!
  have hΦ0 : ∀ β γs, Φ 0 β γs =
      cellPiAvg hl hJ₀ β (fun xs => nativeQCumulantDensity hl xs * ∏ s : Fin V.card, Hfn s (γs s) (xs s)) := by
    intro β γs; dsimp only [Φ]
    have hf0 : Finset.univ.filter (fun s : Fin V.card => s.val < 0) = ∅ := by ext s; simp
    have hfa : Finset.univ.filter (fun s : Fin V.card => 0 ≤ s.val) = Finset.univ := by ext s; simp
    rw [hf0, hfa, Finset.prod_empty, one_mul]
  have hΦV : ∀ β γs, Φ V.card β γs =
      cellPiAvg hl hJ₀ β (nativeQCumulantDensity hl) * ∏ s : Fin V.card, cellProbAvg hl hJ₀ (β s) (Hfn s (γs s)) := by
    intro β γs; dsimp only [Φ]
    have hfa : Finset.univ.filter (fun s : Fin V.card => s.val < V.card) = Finset.univ := by
      ext s; simp
    have hf0 : Finset.univ.filter (fun s : Fin V.card => V.card ≤ s.val) = ∅ := by
      ext s; simp [not_le.mpr s.isLt]
    rw [hfa, hf0]
    simp only [Finset.prod_empty, mul_one]; ring
  -- Reindex the `αs ∈ Sα` sum into `(β ∈ Sβ, γs)` with rotated `γs`!
  let eRot : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀) ≃
      (∀ s : Fin V.card, Fin (gapLen V s) → Fin J₀) :=
    { toFun := fun f s => cast (by rw [finCycPrev_finCycNext]) (f (finCycNext s))
      invFun := fun g s => g (finCycPrev s)
      left_inv := fun f => by
        funext s; dsimp only
        have hc : ∀ (a b : Fin V.card) (hab : a = b), cast (by rw [hab]) (f a) = f b := fun a b hab => by subst hab; rfl
        exact hc _ _ (finCycNext_finCycPrev s)
      right_inv := fun g => by
        funext s; dsimp only
        have hc : ∀ (a b : Fin V.card) (hab : a = b), cast (by rw [hab]) (g a) = g b := fun a b hab => by subst hab; rfl
        exact hc _ _ (finCycPrev_finCycNext s) }
  let eqW (β : Fin V.card → Fin J₀) (s : Fin V.card) (γ : Fin (gapLen V (finCycPrev s)) → Fin J₀) : ℝ :=
    if hpos : 0 < gapLen V (finCycPrev s) then
      if γ ⟨0, hpos⟩ = β s then (J₀ : ℝ) else 0
    else 1
  have hsum_bij : (∑ αs ∈ Sα, ‖nativeCactusCellArray hl hJ₀ (.node V h0 children) αs -
        treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
          (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs‖) =
      ∑ β ∈ Sβ, ∑ γs : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀),
        (∏ s : Fin V.card, eqW β s (γs s)) * |Φ 0 β γs - Φ V.card β γs| := by
    have h1 : (∑ αs ∈ Sα, ‖nativeCactusCellArray hl hJ₀ (.node V h0 children) αs -
          treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
            (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs‖) =
        ∑ p ∈ Sβ ×ˢ (Finset.univ : Finset (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀)),
          (∏ s : Fin V.card, eqW p.1 s (p.2 s)) * |Φ 0 p.1 p.2 - Φ V.card p.1 p.2| := by
      refine Finset.sum_bij (fun αs _ => ((e αs).1, eRot.symm (e αs).2)) ?_ ?_ ?_ ?_
      · intro αs hαs
        rw [Finset.mem_product, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        dsimp [e, splitLabelsEquiv]; rw [outerBlockLabels_zero V h0]
        exact (Finset.mem_filter.mp hαs).2 (Nat.succ_pos k')
      · intro a _ b _ hab
        rcases Prod.mk.inj hab with ⟨h1', h2'⟩
        exact e.injective (Prod.ext h1' (eRot.symm.injective h2'))
      · intro p hp
        refine ⟨e.symm (p.1, eRot p.2), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_filter] at hp
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun _ => ?_⟩
          have h1' : outerBlockLabels V (e.symm (p.1, eRot p.2)) s0 = (e (e.symm (p.1, eRot p.2))).1 s0 := rfl
          rw [outerBlockLabels_zero V h0, e.apply_symm_apply] at h1'
          rw [h1']; exact hp.1.2
        · simp [e.apply_symm_apply, eRot.symm_apply_apply]
      · intro αs _
        rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs,
          treeProd_native_eq_cellPiAvg hl hJ₀ V h0 children αs]
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
        have heqP_eq : (∏ s : Fin V.card,
              if hpos : 0 < gapLen V s then
                if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
              else 1) =
            ∏ s : Fin V.card, eqW (e αs).1 s ((eRot.symm (e αs).2) s) := by
          refine (Fintype.prod_equiv (finCycEquiv V.card).symm _ _ fun s => ?_).symm
          dsimp only [eqW, e, splitLabelsEquiv, eRot, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          change (if hpos : 0 < gapLen V (finCycPrev s) then
              if gapSubword V αs (finCycPrev s) ⟨0, hpos⟩ = outerBlockLabels V αs s then (J₀ : ℝ) else 0 else 1) =
            if hpos : 0 < gapLen V (finCycPrev s) then
              if αs (gapLeftIdx V (finCycPrev s) hpos) = αs (gapRightIdx (Nat.succ_pos k') V (finCycPrev s)) then (J₀ : ℝ) else 0
            else 1
          by_cases hpos : 0 < gapLen V (finCycPrev s)
          · simp only [dif_pos hpos, gapSubword_zero V αs (finCycPrev s) hpos,
              gapRightIdx_eq_outerIdx_finCycNext V h0 (finCycPrev s), finCycNext_finCycPrev s]
            rfl
          · simp only [dif_neg hpos]
        rw [heqP_eq, abs_of_nonneg (Finset.prod_nonneg fun s _ => by dsimp only [eqW]; split_ifs <;> positivity),
          hΦ0, hΦV]
        congr 1; congr 1; congr 1; congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        dsimp only [Hfn]; split_ifs
        · rfl
        · exact (cellProbAvg_const hl hJ₀ _ 1).symm
    rw [h1, Finset.sum_product]
  -- Bound ONE telescoping step `r : Fin V.card` at fixed `β ∈ Sβ`!
  have hstep_r : ∀ (β : Fin V.card → Fin J₀) (r : Fin V.card),
      (∑ γs : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀),
        (∏ s : Fin V.card, eqW β s (γs s)) * |Φ r.val β γs - Φ (r.val + 1) β γs|) ≤
      (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
        ((1 / 2 : ℝ) * Lc * (if 0 < gapLen V (finCycPrev r) then Lch (finCycPrev r) else 0) *
          (∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1)) *
        (coarseMeshDiam hl hJ₀) ^ 2 := by
    intro β r
    -- If `gapLen V (finCycPrev r) = 0`, then `Hfn r = 1` is constant so `Φ r = Φ (r + 1)` identically!
    by_cases hpos_r : 0 < gapLen V (finCycPrev r)
    · -- Split `γs` into `(γ_r, γ_rest)`!
      let eSplit : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀) ≃
          (Fin (gapLen V (finCycPrev r)) → Fin J₀) ×
            (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀) :=
        { toFun := fun γs => (γs r, fun s => γs s.1)
          invFun := fun p s => if hs : s = r then cast (by rw [hs]) p.1 else p.2 ⟨s, hs⟩
          left_inv := fun γs => by
            funext s; dsimp only
            by_cases hs : s = r
            · subst hs; simp
            · simp [hs]
          right_inv := fun ⟨g0, gr⟩ => by refine Prod.ext (by simp) ?_; funext ⟨s, hs⟩; simp [hs] }
      -- For fixed `γ_rest`, express `Φ r - Φ (r + 1)` as `(∏_{s < r} cellProbAvg H_s) * (cellProbAvg (f_r * H_r) - cellProbAvg f_r * cellProbAvg H_r)`!
      have hH_meas : ∀ (s : Fin V.card) (γ : Fin (gapLen V (finCycPrev s)) → Fin J₀),
          AEStronglyMeasurable (Hfn s γ) μ := by
        intro s γ
        by_cases hpos : 0 < gapLen V (finCycPrev s)
        · have hco := (hch_spec (finCycPrev s) hpos hJ₀).1 γ
          have hms : MeasurableSet I := measurableSet_Icc
          have h1 : AEStronglyMeasurable (nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ) μ :=
            ((aestronglyMeasurable_indicator_iff hms).mpr (hco.aestronglyMeasurable hms)).congr
              ((qLaw_ae_mem_Icc hl).mono fun x hx => Set.indicator_of_mem hx _)
          simpa only [Hfn, if_pos hpos] using h1
        · simpa only [Hfn, if_neg hpos] using aestronglyMeasurable_const
      have hH_bd_pt : ∀ (s : Fin V.card) (γ : Fin (gapLen V (finCycPrev s)) → Fin J₀),
          ∀ x ∈ I, |Hfn s γ x| ≤
            if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1 := by
        intro s γ x hx; dsimp only [Hfn]; split_ifs with hpos
        · exact (hch_spec (finCycPrev s) hpos hJ₀).2.1 γ x hx
        · simp
      have hcell_sub_I : ∀ (α : Fin J₀) (x : ℝ), x ∈ coarseCellSet hl hJ₀ α → x ∈ I := fun α x hx =>
        ⟨le_trans (coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1 hx.1.le,
         le_trans hx.2 (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩
      -- Map `Fin V.card` to `Fin ((V.card - 1) + 1)` so we can apply `cellPiAvg_eq_cellProbAvg_insertNth` at `r.cast hm`!
      let rC : Fin ((V.card - 1) + 1) := r.cast hm
      let βC : Fin ((V.card - 1) + 1) → Fin J₀ := fun i => β (i.cast hm.symm)
      let cC (xs : Fin ((V.card - 1) + 1) → ℝ) : ℝ := nativeQCumulantDensity hl (fun s => xs (s.cast hm))
      let eCast : (Fin V.card → ℝ) ≃ᵐ (Fin ((V.card - 1) + 1) → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin ((V.card - 1) + 1) => ℝ) (finCongr hm)
      have hmpCast : MeasurePreserving eCast (Measure.pi fun _ : Fin V.card => μ)
          (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin ((V.card - 1) + 1) => μ) (finCongr hm)
      have hcast_apply : ∀ (xs : Fin ((V.card - 1) + 1) → ℝ) (s : Fin V.card),
          (eCast.symm xs) s = xs (s.cast hm) := fun xs s => by
        have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin ((V.card - 1) + 1) => ℝ) (finCongr hm) (eCast.symm xs) s
        have h2 : eCast (eCast.symm xs) (finCongr hm s) = xs (s.cast hm) := by simp
        rw [← h1]; exact h2
      -- For fixed `gr`, define the conditional function `f_r(xr)` by integrating out all `j : Fin (V.card - 1)`!
      have hinner_gr : ∀ gr : (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
          (∑ γ0 : Fin (gapLen V (finCycPrev r)) → Fin J₀,
            eqW β r γ0 * |Φ r.val β (eSplit.symm (γ0, gr)) - Φ (r.val + 1) β (eSplit.symm (γ0, gr))|) ≤
          ((1 / 2 : ℝ) * Lc * ((J₀ : ℝ) ^ (gapLen V (finCycPrev r)) * Lch (finCycPrev r)) *
            (coarseMeshDiam hl hJ₀) ^ 2) *
          ∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|) := by
        intro gr
        -- Define `Hrest` indexed by `j : Fin (V.card - 1)`: if `r.val < (rC.succAbove j).val` then `Hfn` else `1`!
        let idx (j : Fin (V.card - 1)) : {s : Fin V.card // s ≠ r} :=
          ⟨(rC.succAbove j).cast hm.symm, fun h => by
            have hv := congrArg Fin.val h; dsimp only [rC] at hv
            exact Fin.succAbove_ne rC j (Fin.ext hv)⟩
        let Hgt (j : Fin (V.card - 1)) (x : ℝ) : ℝ :=
          if r.val < (idx j).1.val then Hfn (idx j).1 (gr (idx j)) x else 1
        let f_r (xr : ℝ) : ℝ :=
          cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j)) (fun ys =>
            cC (rC.insertNth xr ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j))
        let grVal (s : Fin V.card) : Fin (gapLen V (finCycPrev s)) → Fin J₀ :=
          if hs : s = r then fun _ => ⟨0, hJ₀⟩ else gr ⟨s, hs⟩
        have hgrVal_ne : ∀ (s : Fin V.card) (hs : s ≠ r), grVal s = gr ⟨s, hs⟩ := fun s hs => dif_neg hs
        -- Identify `Φ r` and `Φ (r + 1)` with `cellProbAvg (β r)` of `f_r * H_r` and `f_r`!
        have hΦ_diff : ∀ γ0 : Fin (gapLen V (finCycPrev r)) → Fin J₀,
            Φ r.val β (eSplit.symm (γ0, gr)) - Φ (r.val + 1) β (eSplit.symm (γ0, gr)) =
              (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
                cellProbAvg hl hJ₀ (β s) (Hfn s (grVal s))) *
              (cellProbAvg hl hJ₀ (β r) (fun xr => f_r xr * Hfn r γ0 xr) -
                cellProbAvg hl hJ₀ (β r) f_r * cellProbAvg hl hJ₀ (β r) (Hfn r γ0)) := by
          intro γ0
          -- Let `γs := eSplit.symm (γ0, gr)`
          let γs := eSplit.symm (γ0, gr)
          have hγs_r : γs r = γ0 := by simp [γs, eSplit]
          have hγs_ne : ∀ (s : Fin V.card) (hs : s ≠ r), γs s = gr ⟨s, hs⟩ := fun s hs => by simp [γs, eSplit, hs]
          -- Helper: transfer `cellPiAvg` on `Fin V.card` to `Fin ((V.card - 1) + 1)` and split at `rC`!
          have hpi_split : ∀ (P : Fin V.card → Prop) [DecidablePred P]
              (F_orig : (Fin V.card → ℝ) → ℝ),
              (∀ xs : Fin V.card → ℝ, F_orig xs =
                nativeQCumulantDensity hl xs * ∏ s ∈ Finset.univ.filter P, Hfn s (γs s) (xs s)) →
              cellPiAvg hl hJ₀ β F_orig =
                cellProbAvg hl hJ₀ (β r) (fun xr =>
                  cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j)) (fun ys =>
                    cC (rC.insertNth xr ys) *
                    (if P r then Hfn r γ0 xr else 1) *
                    ∏ j : Fin (V.card - 1), if P (idx j).1 then Hfn (idx j).1 (gr (idx j)) (ys j) else 1)) := by
            intro P _ F_orig hF_orig
            let F_C (xs : Fin ((V.card - 1) + 1) → ℝ) : ℝ := F_orig (eCast.symm xs)
            have hcast_eq : cellPiAvg hl hJ₀ β F_orig = cellPiAvg hl hJ₀ βC F_C := by
              unfold cellPiAvg
              have hIeq : (∫ xs : Fin V.card → ℝ, (∏ s : Fin V.card, coarseCellInd hl hJ₀ (β s) (xs s)) * F_orig xs
                  ∂(Measure.pi fun _ : Fin V.card => μ)) =
                  ∫ xs : Fin ((V.card - 1) + 1) → ℝ,
                    (∏ s : Fin ((V.card - 1) + 1), coarseCellInd hl hJ₀ (βC s) (xs s)) * F_C xs
                  ∂(Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) := by
                rw [← hmpCast.symm.integral_comp' (fun xs => (∏ s : Fin V.card, coarseCellInd hl hJ₀ (β s) (xs s)) * F_orig xs)]
                refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
                dsimp only [F_C]; congr 1
                refine Fintype.prod_equiv (finCongr hm) _ _ fun s => ?_
                simp only [βC, finCongr_apply, Fin.cast_trans, Fin.cast_eq_self, hcast_apply]
              exact congrArg₂ (· * ·) (congrArg ((J₀ : ℝ) ^ ·) hm) hIeq
            have hFC_int : Integrable (fun xs : Fin ((V.card - 1) + 1) → ℝ =>
                (∏ s : Fin ((V.card - 1) + 1), coarseCellInd hl hJ₀ (βC s) (xs s)) * F_C xs)
                (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) := by
              have hpm : AEStronglyMeasurable (fun xs : Fin ((V.card - 1) + 1) → ℝ =>
                  (∏ s : Fin ((V.card - 1) + 1), coarseCellInd hl hJ₀ (βC s) (xs s)) * F_C xs)
                  (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) := by
                have hind_m : AEStronglyMeasurable (fun xs : Fin ((V.card - 1) + 1) → ℝ =>
                    ∏ s : Fin ((V.card - 1) + 1), coarseCellInd hl hJ₀ (βC s) (xs s))
                    (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) :=
                  Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ =>
                    ((coarseCellInd_measurable hl hJ₀ (βC s)).comp
                      (measurable_pi_apply s : Measurable fun xs : Fin ((V.card - 1) + 1) → ℝ => xs s)).aestronglyMeasurable
                have hFC_eq : F_C = fun xs => cC xs * ∏ s ∈ Finset.univ.filter P, Hfn s (γs s) (xs (s.cast hm)) := by
                  funext xs; dsimp only [F_C]; rw [hF_orig]; simp_rw [hcast_apply]; rfl
                rw [hFC_eq]
                let Kpi' : Set (Fin ((V.card - 1) + 1) → ℝ) := Set.pi Set.univ fun _ => I
                have hms' : MeasurableSet Kpi' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                have hc_cont : ContinuousOn cC Kpi' :=
                  (nativeQCumulantDensity_continuousOn hl V.card).comp
                    (continuousOn_pi.mpr fun s => (continuous_apply (s.cast hm)).continuousOn)
                    (fun xs hxs s _ => hxs (s.cast hm) (Set.mem_univ _))
                have hc_m : AEStronglyMeasurable cC (Measure.pi fun _ : Fin ((V.card - 1) + 1) => μ) :=
                  ((aestronglyMeasurable_indicator_iff hms').mpr (hc_cont.aestronglyMeasurable hms')).congr
                    ((ae_pi_mem_Icc hl ((V.card - 1) + 1)).mono fun xs hxs => Set.indicator_of_mem hxs _)
                refine hind_m.mul (hc_m.mul (Finset.aestronglyMeasurable_fun_prod _ fun s _ => ?_))
                exact (hH_meas s (γs s)).comp_measurePreserving
                  (MeasureTheory.measurePreserving_eval (fun _ : Fin ((V.card - 1) + 1) => μ) (s.cast hm))
              let Bprod : ℝ := Mc * ∏ s : Fin V.card,
                max 1 (if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1)
              refine (integrable_const Bprod).mono' hpm ?_
              filter_upwards [ae_pi_mem_Icc hl ((V.card - 1) + 1)] with xs hxs
              have hxsI : ∀ s : Fin V.card, xs (s.cast hm) ∈ I := fun s => hxs (s.cast hm) (Set.mem_univ _)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1)]
              have h1 : (∏ s : Fin ((V.card - 1) + 1), coarseCellInd hl hJ₀ (βC s) (xs s)) ≤ 1 :=
                Finset.prod_le_one (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).1) (fun s _ => (coarseCellInd_bounds hl hJ₀ _ _).2)
              have h2 : |F_C xs| ≤ Bprod := by
                dsimp only [F_C]; rw [hF_orig]; simp only [hcast_apply, abs_mul, Finset.abs_prod]
                refine mul_le_mul (nativeQCumulantDensity_abs_le hl hxsI) ?_
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
                rw [Finset.prod_filter]
                have hite : ∀ s : Fin V.card, (if P s then |Hfn s (γs s) (xs (s.cast hm))| else 1) ≤
                    max 1 (if 0 < gapLen V (finCycPrev s) then (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) else 1) := by
                  intro s
                  by_cases hPs : P s
                  · rw [if_pos hPs]; exact (hH_bd_pt s (γs s) (xs (s.cast hm)) (hxsI s)).trans (le_max_right _ _)
                  · rw [if_neg hPs]; exact le_max_left _ _
                exact Finset.prod_le_prod (fun s _ => by split_ifs; exact abs_nonneg _; exact zero_le_one) (fun s _ => hite s)
              exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            rw [hcast_eq, cellPiAvg_eq_cellProbAvg_insertNth hl hJ₀ rC βC F_C hFC_int]
            have hβr : βC rC = β r := by simp [βC, rC]
            rw [hβr]
            congr 1; funext xr; congr 1; funext ys
            dsimp only [F_C]; rw [hF_orig]; simp only [cC, hcast_apply]
            rw [mul_assoc]; congr 1
            have hP_eq : (∏ s ∈ Finset.univ.filter P, Hfn s (γs s) (rC.insertNth (α := fun _ => ℝ) xr ys (s.cast hm))) =
                ∏ i : Fin ((V.card - 1) + 1), if P (i.cast hm.symm) then
                  Hfn (i.cast hm.symm) (γs (i.cast hm.symm)) (rC.insertNth (α := fun _ => ℝ) xr ys i) else 1 := by
              rw [Finset.prod_filter]
              exact Fintype.prod_equiv (finCongr hm) _ _ fun s => by simp
            rw [hP_eq, Fin.prod_univ_succAbove _ rC, Fin.insertNth_apply_same]
            have hr_cast : rC.cast hm.symm = r := by ext; simp [rC]
            rw [hr_cast, hγs_r]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Fin.insertNth_apply_succAbove]
            change (if P (idx j).1 then Hfn (idx j).1 (γs (idx j).1) (ys j) else 1) = _
            rw [hγs_ne (idx j).1 (idx j).2]
          -- Apply `hpi_split` to `Φ r.val` (`P s := r.val ≤ s.val`) and `Φ (r.val + 1)` (`P s := r.val + 1 ≤ s.val`)!
          have hΦr_eq : Φ r.val β γs =
              (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
                cellProbAvg hl hJ₀ (β s) (Hfn s (grVal s))) *
              cellProbAvg hl hJ₀ (β r) (fun xr => f_r xr * Hfn r γ0 xr) := by
            dsimp only [Φ]
            congr 1
            · refine Finset.prod_congr rfl fun s hs => ?_
              have hlt : s.val < r.val := (Finset.mem_filter.mp hs).2
              have hne : s ≠ r := fun h => by subst h; exact lt_irrefl _ hlt
              rw [hγs_ne s hne, hgrVal_ne s hne]
            · rw [hpi_split (fun s => r.val ≤ s.val) _ (fun _ => rfl)]
              congr 1; funext xr
              have hpull : cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j))
                  (fun ys => cC (rC.insertNth xr ys) * (if r.val ≤ r.val then Hfn r γ0 xr else 1) *
                    ∏ j : Fin (V.card - 1), if r.val ≤ (idx j).1.val then Hfn (idx j).1 (gr (idx j)) (ys j) else 1) =
                  f_r xr * Hfn r γ0 xr := by
                unfold f_r cellPiAvg
                rw [show (if r.val ≤ r.val then Hfn r γ0 xr else 1) = Hfn r γ0 xr from if_pos le_rfl]
                have hEq_ys : (fun ys : Fin (V.card - 1) → ℝ =>
                    (∏ s : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove s)) (ys s)) *
                    (cC (rC.insertNth xr ys) * Hfn r γ0 xr *
                      ∏ j : Fin (V.card - 1), if r.val ≤ (idx j).1.val then Hfn (idx j).1 (gr (idx j)) (ys j) else 1)) =
                    fun ys => Hfn r γ0 xr *
                      ((∏ s : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove s)) (ys s)) *
                        (cC (rC.insertNth xr ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j))) := by
                  funext ys
                  have hprod_gt : (∏ j : Fin (V.card - 1), if r.val ≤ (idx j).1.val then Hfn (idx j).1 (gr (idx j)) (ys j) else 1) =
                      ∏ j : Fin (V.card - 1), Hgt j (ys j) := by
                    refine Finset.prod_congr rfl fun j _ => ?_
                    have hne : (idx j).1.val ≠ r.val := fun h => (idx j).2 (Fin.ext h)
                    have hiff : r.val ≤ (idx j).1.val ↔ r.val < (idx j).1.val := by omega
                    simp only [Hgt, hiff]
                  rw [hprod_gt]; ring
                rw [hEq_ys, integral_const_mul]; ring
              exact hpull
          have hΦr1_eq : Φ (r.val + 1) β γs =
              (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
                cellProbAvg hl hJ₀ (β s) (Hfn s (grVal s))) *
              (cellProbAvg hl hJ₀ (β r) f_r * cellProbAvg hl hJ₀ (β r) (Hfn r γ0)) := by
            dsimp only [Φ]
            have hfilt_split : Finset.univ.filter (fun s : Fin V.card => s.val < r.val + 1) =
                insert r (Finset.univ.filter (fun s : Fin V.card => s.val < r.val)) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro h
                by_cases hsr : s = r
                · exact Or.inl hsr
                · exact Or.inr (by have : s.val ≠ r.val := fun h' => hsr (Fin.ext h'); omega)
              · rintro (rfl | h)
                · omega
                · omega
            have hr_not_mem : r ∉ Finset.univ.filter (fun s : Fin V.card => s.val < r.val) := by simp
            rw [hfilt_split, Finset.prod_insert hr_not_mem, hγs_r]
            have hpref_eq : (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
                  cellProbAvg hl hJ₀ (β s) (Hfn s (γs s))) =
                ∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
                  cellProbAvg hl hJ₀ (β s) (Hfn s (grVal s)) := by
              refine Finset.prod_congr rfl fun s hs => ?_
              have hne : s ≠ r := fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hs).2
              rw [hγs_ne s hne, hgrVal_ne s hne]
            rw [hpref_eq, hpi_split (fun s => r.val + 1 ≤ s.val) _ (fun _ => rfl)]
            have hfr_eq : (fun xr => cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j))
                (fun ys => cC (rC.insertNth xr ys) * (if r.val + 1 ≤ r.val then Hfn r γ0 xr else 1) *
                  ∏ j : Fin (V.card - 1), if r.val + 1 ≤ (idx j).1.val then Hfn (idx j).1 (gr (idx j)) (ys j) else 1)) = f_r := by
              funext xr; unfold f_r; congr 1; funext ys
              rw [if_neg (Nat.not_succ_le_self r.val), mul_one]; rfl
            rw [hfr_eq]; ring
          rw [hΦr_eq, hΦr1_eq, ← mul_sub]
        -- Bound `f_r` and its Lipschitz constant using `cellPiAvg_abs_le_prod`!
        let Pgt : ℝ := ∏ j : Fin (V.card - 1), cellProbAvg hl hJ₀ (βC (rC.succAbove j)) (fun x => |Hgt j x|)
        have hPgt_nn : 0 ≤ Pgt := Finset.prod_nonneg fun j _ => by
          unfold cellProbAvg
          exact mul_nonneg hJ₀pos.le (integral_nonneg fun x =>
            mul_nonneg (coarseCellInd_bounds hl hJ₀ _ x).1 (abs_nonneg _))
        have hHgt_m : ∀ j : Fin (V.card - 1), AEStronglyMeasurable (Hgt j) μ := fun j => by
          dsimp only [Hgt]; split_ifs; exact hH_meas _ _; exact aestronglyMeasurable_const
        have hHgt_bd : ∀ j : Fin (V.card - 1), ∃ B : ℝ, 0 ≤ B ∧
            ∀ x ∈ coarseCellSet hl hJ₀ (βC (rC.succAbove j)), |Hgt j x| ≤ B := fun j => by
          dsimp only [Hgt]
          by_cases hlt : r.val < (idx j).1.val
          · simp only [if_pos hlt]
            refine ⟨if 0 < gapLen V (finCycPrev (idx j).1) then
              (J₀ : ℝ) ^ (gapLen V (finCycPrev (idx j).1) - 1) * Mch (finCycPrev (idx j).1) else 1,
              by split_ifs; exact mul_nonneg (by positivity) (hMch_nn _); exact zero_le_one,
              fun x hx => hH_bd_pt (idx j).1 (gr (idx j)) x (hcell_sub_I _ x hx)⟩
          · exact ⟨1, zero_le_one, fun _ _ => by simp [hlt]⟩
        have hfr_bd : ∀ x ∈ coarseCellSet hl hJ₀ (β r), |f_r x| ≤ Mc * Pgt := by
          intro x hx
          refine cellPiAvg_abs_le_prod hl hJ₀ _ _ Hgt hMc_nn hHgt_m hHgt_bd fun ys hys => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_right (nativeQCumulantDensity_abs_le hl fun s => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          by_cases hs : s = r
          · rw [hs]; exact (Fin.insertNth_apply_same (α := fun _ => ℝ) rC x ys).symm ▸ hcell_sub_I (β r) x hx
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC) (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
            rw [← hj, Fin.insertNth_apply_succAbove]
            exact hcell_sub_I _ (ys j) (hys j)
        have hfr_lip : ∀ x ∈ coarseCellSet hl hJ₀ (β r), ∀ y ∈ coarseCellSet hl hJ₀ (β r),
            |f_r x - f_r y| ≤ (Lc * Pgt) * |x - y| := by
          intro x hx y hy
          have hsub_eq : f_r x - f_r y =
              cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j)) (fun ys =>
                (cC (rC.insertNth x ys) - cC (rC.insertNth y ys)) * ∏ j : Fin (V.card - 1), Hgt j (ys j)) := by
            unfold f_r cellPiAvg
            rw [← mul_sub]
            congr 1
            have hint_fr : ∀ z ∈ coarseCellSet hl hJ₀ (β r),
                Integrable (fun ys : Fin (V.card - 1) → ℝ =>
                  (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) *
                  (cC (rC.insertNth z ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j)))
                  (Measure.pi fun _ : Fin (V.card - 1) => μ) := by
              intro z hz
              choose Bj hBj_nn hBj_le using hHgt_bd
              let Kpi' : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
              have hms' : MeasurableSet Kpi' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
              have hc_cont : ContinuousOn (fun ys : Fin (V.card - 1) → ℝ => cC (rC.insertNth z ys)) Kpi' :=
                (nativeQCumulantDensity_continuousOn hl V.card).comp
                  (continuousOn_pi.mpr fun s => by
                    by_cases hs : s = r
                    · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact continuousOn_const
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                      simp only [← hj, Fin.insertNth_apply_succAbove]; exact (continuous_apply j).continuousOn)
                  (fun ys hys s _ => by
                    by_cases hs : s = r
                    · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact hcell_sub_I _ z hz
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                      simp only [← hj, Fin.insertNth_apply_succAbove]; exact hys j (Set.mem_univ _))
              have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                  (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) *
                  (cC (rC.insertNth z ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j)))
                  (Measure.pi fun _ : Fin (V.card - 1) => μ) := by
                have hind_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                    ∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j))
                    (Measure.pi fun _ : Fin (V.card - 1) => μ) :=
                  Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin (V.card - 1))) fun j _ =>
                    ((coarseCellInd_measurable hl hJ₀ (βC (rC.succAbove j))).comp
                      (measurable_pi_apply j : Measurable fun ys : Fin (V.card - 1) → ℝ => ys j)).aestronglyMeasurable
                have hc_m := ((aestronglyMeasurable_indicator_iff hms').mpr (hc_cont.aestronglyMeasurable hms')).congr
                  ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                have hprod_m := Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin (V.card - 1))) fun j _ =>
                  (hHgt_m j).comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) j)
                exact hind_m.mul (hc_m.mul hprod_m)
              refine (integrable_const (Mc * ∏ j : Fin (V.card - 1), Bj j)).mono' hpm (Eventually.of_forall fun ys => ?_)
              by_cases hall : ∀ j : Fin (V.card - 1), ys j ∈ coarseCellSet hl hJ₀ (βC (rC.succAbove j))
              · have hind1 : (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) = 1 :=
                  Finset.prod_eq_one fun j _ => by unfold coarseCellInd Set.indicator; simp [hall j]
                rw [Real.norm_eq_abs, hind1, one_mul, abs_mul, Finset.abs_prod]
                refine mul_le_mul (nativeQCumulantDensity_abs_le hl fun s => ?_)
                  (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hBj_le j (ys j) (hall j))
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
                by_cases hs : s = r
                · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact hcell_sub_I _ z hz
                · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                    (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                  simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hall j)
              · push_neg at hall; obtain ⟨j₀, hj₀⟩ := hall
                have hind0 : (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold coarseCellInd Set.indicator; simp [hj₀])
                rw [Real.norm_eq_abs, hind0, zero_mul, abs_zero]
                exact mul_nonneg hMc_nn (Finset.prod_nonneg fun j _ => hBj_nn j)
            rw [← integral_sub (hint_fr x hx) (hint_fr y hy)]
            refine integral_congr_ae (Eventually.of_forall fun ys => by ring)
          rw [hsub_eq]
          refine (cellPiAvg_abs_le_prod hl hJ₀ _ _ Hgt (mul_nonneg hLc_nn (abs_nonneg (x - y))) hHgt_m hHgt_bd fun ys hys => ?_).trans_eq (by ring)
          · rw [abs_mul, Finset.abs_prod]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            have hlip := nativeQCumulantDensity_lipschitz hl
              (xs := fun s : Fin V.card => rC.insertNth (α := fun _ => ℝ) x ys (s.cast hm))
              (ys := fun s : Fin V.card => rC.insertNth (α := fun _ => ℝ) y ys (s.cast hm))
              (fun s => by
                by_cases hs : s = r
                · subst hs; dsimp only; simp only [rC, Fin.insertNth_apply_same]; exact hcell_sub_I _ x hx
                · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                    (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                  dsimp only; simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hys j))
              (fun s => by
                by_cases hs : s = r
                · subst hs; dsimp only; simp only [rC, Fin.insertNth_apply_same]; exact hcell_sub_I _ y hy
                · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                    (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                  dsimp only; simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hys j))
            have hsum_xy : (∑ s : Fin V.card,
                |rC.insertNth (α := fun _ => ℝ) x ys (s.cast hm) -
                  rC.insertNth (α := fun _ => ℝ) y ys (s.cast hm)|) = |x - y| := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
              have hrest0 : (∑ s ∈ Finset.univ.erase r,
                  |rC.insertNth (α := fun _ => ℝ) x ys (s.cast hm) -
                    rC.insertNth (α := fun _ => ℝ) y ys (s.cast hm)|) = 0 :=
                Finset.sum_eq_zero fun s hs => by
                  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                    (fun h => Finset.ne_of_mem_erase hs (by ext; simpa [rC] using congrArg Fin.val h))
                  simp only [← hj, Fin.insertNth_apply_succAbove, sub_self, abs_zero]
              rw [hrest0, add_zero]; simp [rC]
            rw [hsum_xy] at hlip
            exact hlip
        -- Also `f_r` is `ContinuousOn I` (hence `AEStronglyMeasurable μ`) since it is Lipschitz on `I`!
        have hfr_aesm : AEStronglyMeasurable f_r μ := by
          -- Even simpler: `f_r` is continuous on `coarseCellSet (β r)` (from `hfr_lip`) and zero-irrelevant outside,
          -- actually `f_r` is Lipschitz on ALL of `I` by the exact same `hfr_lip` proof — or just apply `ContinuousOn`
          -- on `coarseCellSet (β r)`? Wait: `sum_cellProbAvg_cov_le` needs `AEStronglyMeasurable f_r μ` on ALL of `ℝ`,
          -- which follows from `ContinuousOn f_r I` via `tendsto_integral_filter_of_dominated_convergence`!
          have hco_fr : ContinuousOn f_r I := by
            rw [Metric.continuousOn_iff]
            intro x hx ε hε
            -- By the identical `hfr_lip` estimate on `I`, `|f_r x - f_r y| ≤ Lc * Pgt * |x - y|` for ALL `x, y ∈ I`!
            have hfr_lip_I : ∀ x' ∈ I, ∀ y' ∈ I, |f_r x' - f_r y'| ≤ (Lc * Pgt) * |x' - y'| := by
              intro x' hx' y' hy'
              have hsub_eq : f_r x' - f_r y' =
                  cellPiAvg hl hJ₀ (fun j : Fin (V.card - 1) => βC (rC.succAbove j)) (fun ys =>
                    (cC (rC.insertNth x' ys) - cC (rC.insertNth y' ys)) * ∏ j : Fin (V.card - 1), Hgt j (ys j)) := by
                unfold f_r cellPiAvg; rw [← mul_sub]; congr 1
                have hint_fr : ∀ z ∈ I,
                    Integrable (fun ys : Fin (V.card - 1) → ℝ =>
                      (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) *
                      (cC (rC.insertNth z ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j)))
                      (Measure.pi fun _ : Fin (V.card - 1) => μ) := by
                  intro z hz
                  choose Bj hBj_nn hBj_le using hHgt_bd
                  let Kpi' : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
                  have hms' : MeasurableSet Kpi' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                  have hc_cont : ContinuousOn (fun ys : Fin (V.card - 1) → ℝ => cC (rC.insertNth z ys)) Kpi' :=
                    (nativeQCumulantDensity_continuousOn hl V.card).comp
                      (continuousOn_pi.mpr fun s => by
                        by_cases hs : s = r
                        · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact continuousOn_const
                        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                            (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                          simp only [← hj, Fin.insertNth_apply_succAbove]; exact (continuous_apply j).continuousOn)
                      (fun ys hys s _ => by
                        by_cases hs : s = r
                        · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact hz
                        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                            (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                          simp only [← hj, Fin.insertNth_apply_succAbove]; exact hys j (Set.mem_univ _))
                  have hpm : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                      (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) *
                      (cC (rC.insertNth z ys) * ∏ j : Fin (V.card - 1), Hgt j (ys j)))
                      (Measure.pi fun _ : Fin (V.card - 1) => μ) := by
                    have hind_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                        ∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j))
                        (Measure.pi fun _ : Fin (V.card - 1) => μ) :=
                      Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin (V.card - 1))) fun j _ =>
                        ((coarseCellInd_measurable hl hJ₀ (βC (rC.succAbove j))).comp
                          (measurable_pi_apply j : Measurable fun ys : Fin (V.card - 1) → ℝ => ys j)).aestronglyMeasurable
                    have hc_m := ((aestronglyMeasurable_indicator_iff hms').mpr (hc_cont.aestronglyMeasurable hms')).congr
                      ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
                    have hprod_m := Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin (V.card - 1))) fun j _ =>
                      (hHgt_m j).comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) j)
                    exact hind_m.mul (hc_m.mul hprod_m)
                  refine (integrable_const (Mc * ∏ j : Fin (V.card - 1), Bj j)).mono' hpm (Eventually.of_forall fun ys => ?_)
                  by_cases hall : ∀ j : Fin (V.card - 1), ys j ∈ coarseCellSet hl hJ₀ (βC (rC.succAbove j))
                  · have hind1 : (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) = 1 :=
                      Finset.prod_eq_one fun j _ => by unfold coarseCellInd Set.indicator; simp [hall j]
                    rw [Real.norm_eq_abs, hind1, one_mul, abs_mul, Finset.abs_prod]
                    refine mul_le_mul (nativeQCumulantDensity_abs_le hl fun s => ?_)
                      (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hBj_le j (ys j) (hall j))
                      (Finset.prod_nonneg fun _ _ => abs_nonneg _) hMc_nn
                    by_cases hs : s = r
                    · subst hs; simp only [rC, Fin.insertNth_apply_same]; exact hz
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                      simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hall j)
                  · push_neg at hall; obtain ⟨j₀, hj₀⟩ := hall
                    have hind0 : (∏ j : Fin (V.card - 1), coarseCellInd hl hJ₀ (βC (rC.succAbove j)) (ys j)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold coarseCellInd Set.indicator; simp [hj₀])
                    rw [Real.norm_eq_abs, hind0, zero_mul, abs_zero]
                    exact mul_nonneg hMc_nn (Finset.prod_nonneg fun j _ => hBj_nn j)
                rw [← integral_sub (hint_fr x' hx') (hint_fr y' hy')]
                refine integral_congr_ae (Eventually.of_forall fun ys => by ring)
              rw [hsub_eq]
              refine (cellPiAvg_abs_le_prod hl hJ₀ _ _ Hgt (mul_nonneg hLc_nn (abs_nonneg (x' - y'))) hHgt_m hHgt_bd fun ys hys => ?_).trans_eq (by ring)
              · rw [abs_mul, Finset.abs_prod]
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                have hlip := nativeQCumulantDensity_lipschitz hl
                  (xs := fun s : Fin V.card => rC.insertNth (α := fun _ => ℝ) x' ys (s.cast hm))
                  (ys := fun s : Fin V.card => rC.insertNth (α := fun _ => ℝ) y' ys (s.cast hm))
                  (fun s => by
                    by_cases hs : s = r
                    · subst hs; dsimp only; simp only [rC, Fin.insertNth_apply_same]; exact hx'
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                      dsimp only; simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hys j))
                  (fun s => by
                    by_cases hs : s = r
                    · subst hs; dsimp only; simp only [rC, Fin.insertNth_apply_same]; exact hy'
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => hs (by ext; simpa [rC] using congrArg Fin.val h))
                      dsimp only; simp only [← hj, Fin.insertNth_apply_succAbove]; exact hcell_sub_I _ (ys j) (hys j))
                have hsum_xy : (∑ s : Fin V.card,
                    |rC.insertNth (α := fun _ => ℝ) x' ys (s.cast hm) -
                      rC.insertNth (α := fun _ => ℝ) y' ys (s.cast hm)|) = |x' - y'| := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
                  have hrest0 : (∑ s ∈ Finset.univ.erase r,
                      |rC.insertNth (α := fun _ => ℝ) x' ys (s.cast hm) -
                        rC.insertNth (α := fun _ => ℝ) y' ys (s.cast hm)|) = 0 :=
                    Finset.sum_eq_zero fun s hs => by
                      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := s.cast hm) (y := rC)
                        (fun h => Finset.ne_of_mem_erase hs (by ext; simpa [rC] using congrArg Fin.val h))
                      simp only [← hj, Fin.insertNth_apply_succAbove, sub_self, abs_zero]
                  rw [hrest0, add_zero]; simp [rC]
                rw [hsum_xy] at hlip; exact hlip
            refine ⟨ε / (Lc * Pgt + 1), by positivity, fun y hy hdist => ?_⟩
            rw [Real.dist_eq] at hdist ⊢
            have h1 := hfr_lip_I y hy x hx
            have hden : 0 < Lc * Pgt + 1 := by positivity
            calc |f_r y - f_r x| ≤ (Lc * Pgt) * |y - x| := h1
              _ ≤ (Lc * Pgt + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
              _ < (Lc * Pgt + 1) * (ε / (Lc * Pgt + 1)) := mul_lt_mul_of_pos_left hdist hden
              _ = ε := mul_div_cancel₀ ε hden.ne'
          have hms : MeasurableSet I := measurableSet_Icc
          exact ((aestronglyMeasurable_indicator_iff hms).mpr (hco_fr.aestronglyMeasurable hms)).congr
            ((qLaw_ae_mem_Icc hl).mono fun x hx => Set.indicator_of_mem hx _)
        -- Now apply `sum_cellProbAvg_cov_le` to the filtered sum over `γ0` with `γ0 0 = β r`!
        let Sγ0 : Finset (Fin (gapLen V (finCycPrev r)) → Fin J₀) :=
          Finset.univ.filter (fun γ0 => γ0 ⟨0, hpos_r⟩ = β r)
        have hcov := sum_cellProbAvg_cov_le hl hJ₀ (β r) Sγ0 f_r (fun γ0 => Hfn r γ0)
          (Mf := Mc * Pgt)
          (Mg := (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * Mch (finCycPrev r))
          (Lf := Lc * Pgt)
          (Lsum := (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * Lch (finCycPrev r))
          (mul_nonneg hMc_nn hPgt_nn) (mul_nonneg (by positivity) (hMch_nn (finCycPrev r)))
          (mul_nonneg hLc_nn hPgt_nn) (mul_nonneg (by positivity) (hLch_nn (finCycPrev r)))
          hfr_aesm (fun γ0 _ => hH_meas r γ0) hfr_bd
          (fun γ0 _ x hx => by
            simpa only [if_pos hpos_r] using hH_bd_pt r γ0 x (hcell_sub_I (β r) x hx))
          hfr_lip
          (fun x hx y hy => by
            have hlip_r := (hch_spec (finCycPrev r) hpos_r hJ₀).2.2.2 (β r) x (hcell_sub_I _ x hx) y (hcell_sub_I _ y hy)
            have hinv_cancel : (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * ((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev r) - 1)) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hJ₀pos.ne', one_pow]
            simp only [Hfn, if_pos hpos_r]
            calc ∑ γ0 ∈ Sγ0, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev r)) γ0 x -
                    nativeCactusSmoothFn hl hJ₀ (children (finCycPrev r)) γ0 y|
                = (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) *
                    (((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev r) - 1)) * ∑ γ0 ∈ Sγ0,
                      |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev r)) γ0 x -
                        nativeCactusSmoothFn hl hJ₀ (children (finCycPrev r)) γ0 y|) := by
                    rw [← mul_assoc, hinv_cancel, one_mul]
              _ ≤ (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * (Lch (finCycPrev r) * |x - y|) :=
                    mul_le_mul_of_nonneg_left hlip_r (by positivity)
              _ = (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * Lch (finCycPrev r) * |x - y| := by ring)
        -- Combine the prefix `∏_{s < r} |cellProbAvg (β s) (Hfn s (grVal s))|` and `Pgt = ∏_{s > r} cellProbAvg (β s) |Hfn s (grVal s)|`!
        let prefAbs : ℝ := ∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
          |cellProbAvg hl hJ₀ (β s) (Hfn s (grVal s))|
        have hpref_le : prefAbs ≤ ∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
            cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s (grVal s) x|) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
          unfold cellProbAvg
          rw [abs_mul, abs_of_pos hJ₀pos]
          refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_) hJ₀pos.le
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ _ x).1]
        have hPgt_eq : Pgt = ∏ s ∈ Finset.univ.filter (fun s : Fin V.card => r.val < s.val),
            cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s (grVal s) x|) := by
          dsimp only [Pgt]
          have h1 : ∀ j : Fin (V.card - 1),
              cellProbAvg hl hJ₀ (βC (rC.succAbove j)) (fun x => |Hgt j x|) =
                if r.val < (idx j).1.val then
                  cellProbAvg hl hJ₀ (β (idx j).1) (fun x => |Hfn (idx j).1 (gr (idx j)) x|)
                else 1 := by
            intro j; dsimp only [Hgt, idx, βC]
            by_cases hlt : r.val < ((rC.succAbove j).cast hm.symm).val
            · simp only [if_pos hlt]
            · simp only [if_neg hlt, abs_one, cellProbAvg_const]
          simp_rw [h1, ← Finset.prod_filter]
          refine Finset.prod_bij (fun j _ => (idx j).1)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun a _ b _ hab => by
              have hval := congrArg Fin.val hab
              exact Fin.succAbove_right_injective (Fin.ext (by simpa [idx] using hval)))
            (fun s hs => by
              have hlt : r.val < s.val := (Finset.mem_filter.mp hs).2
              have hne : s.cast hm ≠ rC := fun h => by have := congrArg Fin.val h; dsimp [rC] at this; omega
              obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
              refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simpa [idx, hj] using hlt
              · ext; simp [idx, hj])
            (fun j _ => by rw [hgrVal_ne (idx j).1 (idx j).2])
        have hprod_comb : (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => s.val < r.val),
              cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s (grVal s) x|)) *
            (∏ s ∈ Finset.univ.filter (fun s : Fin V.card => r.val < s.val),
              cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s (grVal s) x|)) =
            ∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|) := by
          have hdisj : Disjoint (Finset.univ.filter (fun s : Fin V.card => s.val < r.val))
              (Finset.univ.filter (fun s : Fin V.card => r.val < s.val)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
          have hunion : Finset.univ.filter (fun s : Fin V.card => s.val < r.val) ∪
              Finset.univ.filter (fun s : Fin V.card => r.val < s.val) = Finset.univ.erase r := by
            ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro (h | h)
              · exact ⟨fun heq => by subst heq; omega, trivial⟩
              · exact ⟨fun heq => by subst heq; omega, trivial⟩
            · intro hne; have : s.val ≠ r.val := fun h => hne.1 (Fin.ext h); omega
          rw [← Finset.prod_union hdisj, hunion]
          refine Finset.prod_bij (fun s hs => ⟨s, Finset.ne_of_mem_erase hs⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
            fun s hs => by rw [hgrVal_ne s (Finset.ne_of_mem_erase hs)]
        have hsum_eq : (∑ γ0 : Fin (gapLen V (finCycPrev r)) → Fin J₀,
              eqW β r γ0 * |Φ r.val β (eSplit.symm (γ0, gr)) - Φ (r.val + 1) β (eSplit.symm (γ0, gr))|) =
            (J₀ : ℝ) * prefAbs * ∑ γ0 ∈ Sγ0,
              |cellProbAvg hl hJ₀ (β r) (fun xr => f_r xr * Hfn r γ0 xr) -
                cellProbAvg hl hJ₀ (β r) f_r * cellProbAvg hl hJ₀ (β r) (Hfn r γ0)| := by
          simp_rw [hΦ_diff, abs_mul, Finset.abs_prod]
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun γ0 _ => ?_
          dsimp only [eqW, prefAbs]
          rw [dif_pos hpos_r]
          split_ifs <;> ring
        rw [hsum_eq]
        have hpow_r : (J₀ : ℝ) * (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) = (J₀ : ℝ) ^ (gapLen V (finCycPrev r)) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_r]
        calc (J₀ : ℝ) * prefAbs * ∑ γ0 ∈ Sγ0, _
            ≤ (J₀ : ℝ) * prefAbs * ((1 / 2 : ℝ) * (Lc * Pgt) * ((J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1) * Lch (finCycPrev r)) *
                (coarseMeshDiam hl hJ₀) ^ 2) :=
              mul_le_mul_of_nonneg_left hcov (mul_nonneg hJ₀pos.le (Finset.prod_nonneg fun _ _ => abs_nonneg _))
          _ = ((1 / 2 : ℝ) * Lc * (((J₀ : ℝ) * (J₀ : ℝ) ^ (gapLen V (finCycPrev r) - 1)) * Lch (finCycPrev r)) *
                (coarseMeshDiam hl hJ₀) ^ 2) * (prefAbs * Pgt) := by ring
          _ ≤ ((1 / 2 : ℝ) * Lc * ((J₀ : ℝ) ^ (gapLen V (finCycPrev r)) * Lch (finCycPrev r)) *
                (coarseMeshDiam hl hJ₀) ^ 2) *
                (∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|)) := by
              rw [hpow_r]
              refine mul_le_mul_of_nonneg_left ?_ (by
                exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLc_nn)
                  (mul_nonneg (by positivity) (hLch_nn (finCycPrev r)))) (sq_nonneg _))
              rw [← hprod_comb, ← hPgt_eq]
              exact mul_le_mul_of_nonneg_right hpref_le hPgt_nn
      -- Now sum `hinner_gr` over all `gr` via `eSplit` and `Fintype.prod_sum`!
      rw [← eSplit.symm.sum_comp (fun γs => (∏ s : Fin V.card, eqW β s (γs s)) * |Φ r.val β γs - Φ (r.val + 1) β γs|),
        Fintype.sum_prod_type_right]
      have hterm_split : ∀ (gr : ∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀)
          (γ0 : Fin (gapLen V (finCycPrev r)) → Fin J₀),
          (∏ s : Fin V.card, eqW β s (eSplit.symm (γ0, gr) s)) =
            (∏ s : {s : Fin V.card // s ≠ r}, eqW β s.1 (gr s)) * eqW β r γ0 := by
        intro gr γ0
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
        congr 1
        · refine Finset.prod_bij (fun s hs => ⟨s, Finset.ne_of_mem_erase hs⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
            fun s hs => by simp [eSplit, Finset.ne_of_mem_erase hs]
        · simp [eSplit]
      simp_rw [hterm_split, mul_assoc, ← Finset.mul_sum]
      have hsum_gr : (∑ gr : (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
            (∏ s : {s : Fin V.card // s ≠ r}, eqW β s.1 (gr s)) *
              (∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|))) ≤
          ∏ s ∈ Finset.univ.erase r,
            if 0 < gapLen V (finCycPrev s) then
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s)
            else 1 := by
        simp_rw [← Finset.prod_mul_distrib]
        have hps := (Fintype.prod_sum (fun (s : {s : Fin V.card // s ≠ r}) (γ : Fin (gapLen V (finCycPrev s.1)) → Fin J₀) =>
          eqW β s.1 γ * cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 γ x|))).symm
        rw [hps]
        have hbij_r : (∏ s : {s : Fin V.card // s ≠ r}, ∑ γ, eqW β s.1 γ * cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 γ x|)) =
            ∏ s ∈ Finset.univ.erase r, ∑ γ, eqW β s γ * cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s γ x|) :=
          Finset.prod_bij (fun s _ => s.1) (fun s _ => Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun s hs => ⟨⟨s, Finset.ne_of_mem_erase hs⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij_r]
        refine Finset.prod_le_prod (fun s _ => Finset.sum_nonneg fun γ _ =>
          mul_nonneg (by dsimp only [eqW]; split_ifs <;> positivity)
            (by unfold cellProbAvg; exact mul_nonneg hJ₀pos.le (integral_nonneg fun x =>
              mul_nonneg (coarseCellInd_bounds hl hJ₀ _ x).1 (abs_nonneg _)))) fun s _ => ?_
        by_cases hpos : 0 < gapLen V (finCycPrev s)
        · rw [if_pos hpos]
          let Sγs : Finset (Fin (gapLen V (finCycPrev s)) → Fin J₀) :=
            Finset.univ.filter (fun γ : Fin (gapLen V (finCycPrev s)) → Fin J₀ => γ ⟨0, hpos⟩ = β s)
          have hfilt : (∑ γ : Fin (gapLen V (finCycPrev s)) → Fin J₀,
                eqW β s γ * cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s γ x|)) =
              (J₀ : ℝ) * cellProbAvg hl hJ₀ (β s) (fun x =>
                ∑ γ ∈ Sγs, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|) := by
            unfold cellProbAvg
            have hterm_eq : ∀ γ : Fin (gapLen V (finCycPrev s)) → Fin J₀,
                eqW β s γ * ((J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ (β s) x * |Hfn s γ x| ∂μ) =
                  (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ (β s) x * (eqW β s γ * |Hfn s γ x|) ∂μ := fun γ => by
              rw [mul_left_comm (eqW β s γ), ← integral_const_mul]
              congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
            rw [Finset.sum_congr rfl fun γ _ => hterm_eq γ, ← Finset.mul_sum, ← integral_finset_sum]
            · congr 1
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only [Sγs]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun γ _ => ?_
              dsimp only [eqW, Hfn]; rw [dif_pos hpos, if_pos hpos]; split_ifs <;> ring
            · intro γ _
              have hbd_eq : 0 ≤ |eqW β s γ| * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s)) :=
                mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (hMch_nn _))
              refine (integrable_const (|eqW β s γ| * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s)))).mono'
                ((coarseCellInd_measurable hl hJ₀ (β s)).aestronglyMeasurable.mul
                  (aestronglyMeasurable_const.mul (hH_meas s γ).norm))
                (Eventually.of_forall fun x => ?_)
              rw [Real.norm_eq_abs]; unfold coarseCellInd Set.indicator
              by_cases hx : x ∈ coarseCellSet hl hJ₀ (β s)
              · simp only [hx, ↓reduceIte, one_mul, abs_mul, abs_abs]
                exact mul_le_mul_of_nonneg_left
                  (by simpa only [if_pos hpos] using hH_bd_pt s γ x (hcell_sub_I _ x hx)) (abs_nonneg _)
              · simp only [hx, ↓reduceIte, zero_mul, abs_zero]; exact hbd_eq
          rw [hfilt]
          have hcell_le : cellProbAvg hl hJ₀ (β s) (fun x =>
                ∑ γ ∈ Sγs, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|) ≤
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) := by
            have hsum_m : AEStronglyMeasurable (fun x => ∑ γ ∈ Sγs,
                |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|) μ :=
              Finset.aestronglyMeasurable_fun_sum Sγs fun γ _ => by
                simpa only [Hfn, if_pos hpos] using (hH_meas s γ).norm
            refine (le_abs_self _).trans (cellProbAvg_abs_le hl hJ₀ (β s)
              (M := (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s))
              (mul_nonneg (by positivity) (hMch_nn _)) hsum_m fun x hx => ?_)
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
            have hsl := (hch_spec (finCycPrev s) hpos hJ₀).2.2.1 (β s) x (hcell_sub_I _ x hx)
            have hinv : (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * ((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hJ₀pos.ne', one_pow]
            calc ∑ γ ∈ Sγs, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|
                = (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) *
                    (((J₀ : ℝ)⁻¹ ^ (gapLen V (finCycPrev s) - 1)) *
                      ∑ γ ∈ Sγs, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|) := by
                    rw [← mul_assoc, hinv, one_mul]
              _ ≤ (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s) :=
                    mul_le_mul_of_nonneg_left hsl (by positivity)
          have hpow_s : (J₀ : ℝ) * (J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) = (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          calc (J₀ : ℝ) * cellProbAvg hl hJ₀ (β s) (fun x =>
                ∑ γ ∈ Sγs, |nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) γ x|)
              ≤ (J₀ : ℝ) * ((J₀ : ℝ) ^ (gapLen V (finCycPrev s) - 1) * Mch (finCycPrev s)) :=
                mul_le_mul_of_nonneg_left hcell_le hJ₀pos.le
            _ = (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) := by rw [← mul_assoc, hpow_s]
        · rw [if_neg hpos]
          have hg0 : gapLen V (finCycPrev s) = 0 := Nat.eq_zero_of_not_pos hpos
          have hcard1 : (Finset.univ : Finset (Fin (gapLen V (finCycPrev s)) → Fin J₀)).card = 1 := by simp [hg0]
          have h1 : ∀ γ : Fin (gapLen V (finCycPrev s)) → Fin J₀,
              eqW β s γ * cellProbAvg hl hJ₀ (β s) (fun x => |Hfn s γ x|) = 1 := fun γ => by
            simp only [eqW, Hfn, dif_neg hpos, if_neg hpos, abs_one, cellProbAvg_const, mul_one]
          simp_rw [h1]; rw [Finset.sum_const, hcard1, one_smul]
      have hpow_tot : (J₀ : ℝ) ^ (gapLen V (finCycPrev r)) *
            (∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) else 1) =
          (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
            ∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1 := by
        have h1 : (∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s) else 1) =
            (J₀ : ℝ) ^ (∑ s ∈ Finset.univ.erase r, gapLen V (finCycPrev s)) *
            ∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1 := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          split_ifs with hpos
          · rfl
          · rw [Nat.eq_zero_of_not_pos hpos, pow_zero, mul_one]
        rw [h1, ← mul_assoc, ← pow_add, Finset.add_sum_erase Finset.univ (fun s => gapLen V (finCycPrev s)) (Finset.mem_univ r)]
        congr 2
        exact Fintype.sum_equiv (finCycEquiv V.card).symm _ _ fun _ => rfl
      let Cfac : ℝ := (1 / 2 : ℝ) * Lc * ((J₀ : ℝ) ^ (gapLen V (finCycPrev r)) * Lch (finCycPrev r)) *
        (coarseMeshDiam hl hJ₀) ^ 2
      have hCfac_nn : 0 ≤ Cfac :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLc_nn)
          (mul_nonneg (by positivity) (hLch_nn (finCycPrev r)))) (sq_nonneg _)
      have hsum_step1 : (∑ gr : (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
            (∏ s : {s : Fin V.card // s ≠ r}, eqW β s.1 (gr s)) *
              ∑ γ0, eqW β r γ0 * |Φ r.val β (eSplit.symm (γ0, gr)) - Φ (r.val + 1) β (eSplit.symm (γ0, gr))|) ≤
          Cfac * ∑ gr : (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
            (∏ s : {s : Fin V.card // s ≠ r}, eqW β s.1 (gr s)) *
              (∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun gr _ => ?_
        have heqW_nn : ∀ s : {s : Fin V.card // s ≠ r}, 0 ≤ eqW β s.1 (gr s) := fun s => by
          dsimp only [eqW]; split_ifs <;> positivity
        have h1 := mul_le_mul_of_nonneg_left (hinner_gr gr)
          (Finset.prod_nonneg (s := Finset.univ) fun s _ => heqW_nn s)
        exact h1.trans_eq (by ring)
      have hsum_step2 : Cfac * (∑ gr : (∀ s : {s : Fin V.card // s ≠ r}, Fin (gapLen V (finCycPrev s.1)) → Fin J₀),
            (∏ s : {s : Fin V.card // s ≠ r}, eqW β s.1 (gr s)) *
              (∏ s : {s : Fin V.card // s ≠ r}, cellProbAvg hl hJ₀ (β s.1) (fun x => |Hfn s.1 (gr s) x|))) ≤
          Cfac * ∏ s ∈ Finset.univ.erase r,
            if 0 < gapLen V (finCycPrev s) then
              (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s)
            else 1 :=
        mul_le_mul_of_nonneg_left hsum_gr hCfac_nn
      refine (hsum_step1.trans hsum_step2).trans_eq ?_
      rw [if_pos hpos_r]
      have hprod_rhs : Cfac * (∏ s ∈ Finset.univ.erase r,
              if 0 < gapLen V (finCycPrev s) then
                (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s)
              else 1) =
          ((1 / 2 : ℝ) * Lc * Lch (finCycPrev r) * (coarseMeshDiam hl hJ₀) ^ 2) *
            ((J₀ : ℝ) ^ (gapLen V (finCycPrev r)) *
              ∏ s ∈ Finset.univ.erase r,
                if 0 < gapLen V (finCycPrev s) then
                  (J₀ : ℝ) ^ (gapLen V (finCycPrev s)) * Mch (finCycPrev s)
                else 1) := by dsimp only [Cfac]; ring
      rw [hprod_rhs, hpow_tot]; ring
    · -- Trivial case `¬ 0 < gapLen V (finCycPrev r)`: `Hfn r = 1`, so `Φ r = Φ (r + 1)`!
      rw [if_neg hpos_r, mul_zero, zero_mul, mul_zero, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun γs _ => ?_)
      have heq : Φ r.val β γs = Φ (r.val + 1) β γs := by
        dsimp only [Φ]
        have hHr1 : Hfn r (γs r) = fun _ => 1 := by funext x; simp [Hfn, hpos_r]
        have hfilt1 : Finset.univ.filter (fun s : Fin V.card => s.val < r.val + 1) =
            insert r (Finset.univ.filter (fun s : Fin V.card => s.val < r.val)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases hsr : s = r
            · exact Or.inl hsr
            · exact Or.inr (by have : s.val ≠ r.val := fun h' => hsr (Fin.ext h'); omega)
          · rintro (rfl | h) <;> omega
        have hfilt2 : Finset.univ.filter (fun s : Fin V.card => r.val ≤ s.val) =
            insert r (Finset.univ.filter (fun s : Fin V.card => r.val + 1 ≤ s.val)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases hsr : s = r
            · exact Or.inl hsr
            · exact Or.inr (by have : s.val ≠ r.val := fun h' => hsr (Fin.ext h'); omega)
          · rintro (rfl | h) <;> omega
        rw [hfilt1, Finset.prod_insert (by simp), hHr1, cellProbAvg_const, one_mul]
        congr 1; unfold cellPiAvg; congr 1
        refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
        dsimp only
        rw [hfilt2, Finset.prod_insert (by simp), hHr1, one_mul]
      rw [heq, sub_self, abs_zero, mul_zero]
  -- Telescope `|Φ 0 - Φ V.card| ≤ ∑ r : Fin V.card, |Φ r - Φ (r + 1)|` and sum over `β ∈ Sβ`!
  have htele_abs : ∀ β γs, |Φ 0 β γs - Φ V.card β γs| ≤ ∑ r : Fin V.card, |Φ r.val β γs - Φ (r.val + 1) β γs| := by
    intro β γs
    have hsum_t : ∀ (m : ℕ) (hm : m ≤ V.card),
        ∑ r : Fin m, (Φ r.val β γs - Φ (r.val + 1) β γs) = Φ 0 β γs - Φ m β γs := by
      intro m; induction m with
      | zero => intro _; simp
      | succ t iht =>
        intro ht; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [iht (Nat.le_of_succ_le ht)]; ring
    rw [← hsum_t V.card le_rfl]
    exact Finset.abs_sum_le_sum_abs _ _
  have hSβ_card : Sβ.card = J₀ ^ (V.card - 1) := by
    let eβ : (Fin (V.card - 1) → Fin J₀) ≃ {β : Fin V.card → Fin J₀ // β s0 = α₀} :=
      { toFun := fun g => ⟨fun s => if hs : s.val = 0 then α₀ else g ⟨s.val - 1, by have := s.isLt; omega⟩, by simp [s0]⟩
        invFun := fun f t => f.1 ⟨t.val + 1, by have := t.isLt; omega⟩
        left_inv := fun g => by funext t; simp
        right_inv := fun f => Subtype.ext (by
          funext s; by_cases hs : s.val = 0
          · simp only [dif_pos hs]; have hs_eq : s = s0 := Fin.ext hs; rw [hs_eq, f.2]
          · simp only [dif_neg hs]; exact congrArg f.1 (Fin.ext (by dsimp only; omega))) }
    have h1 := Fintype.card_congr eβ
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    have h2 : Fintype.card {β : Fin V.card → Fin J₀ // β s0 = α₀} = Sβ.card := Fintype.card_subtype _
    omega
  change ((J₀ : ℝ)⁻¹ ^ (k' + 1 - 1)) * ∑ αs ∈ Sα, _ ≤ _
  rw [Nat.add_sub_cancel, hsum_bij]
  have hper_β : ∀ β ∈ Sβ,
      (∑ γs : (∀ s : Fin V.card, Fin (gapLen V (finCycPrev s)) → Fin J₀),
        (∏ s : Fin V.card, eqW β s (γs s)) * |Φ 0 β γs - Φ V.card β γs|) ≤
      (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) * C_tot * (coarseMeshDiam hl hJ₀) ^ 2 := by
    intro β _
    calc ∑ γs, (∏ s : Fin V.card, eqW β s (γs s)) * |Φ 0 β γs - Φ V.card β γs|
        ≤ ∑ γs, (∏ s : Fin V.card, eqW β s (γs s)) * ∑ r : Fin V.card, |Φ r.val β γs - Φ (r.val + 1) β γs| :=
          Finset.sum_le_sum fun γs _ => mul_le_mul_of_nonneg_left (htele_abs β γs)
            (Finset.prod_nonneg fun s _ => by dsimp only [eqW]; split_ifs <;> positivity)
      _ = ∑ r : Fin V.card, ∑ γs, (∏ s : Fin V.card, eqW β s (γs s)) * |Φ r.val β γs - Φ (r.val + 1) β γs| := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ r : Fin V.card, ((J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) *
            ((1 / 2 : ℝ) * Lc * (if 0 < gapLen V (finCycPrev r) then Lch (finCycPrev r) else 0) *
              (∏ s ∈ Finset.univ.erase r, if 0 < gapLen V (finCycPrev s) then Mch (finCycPrev s) else 1)) *
            (coarseMeshDiam hl hJ₀) ^ 2) := Finset.sum_le_sum fun r _ => hstep_r β r
      _ = (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) * C_tot * (coarseMeshDiam hl hJ₀) ^ 2 := by
          dsimp only [C_tot]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcanc : ((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s)) = 1 := by
    rw [← pow_add, hpow_sum, ← mul_pow, inv_mul_cancel₀ hJ₀pos.ne', one_pow]
  calc ((J₀ : ℝ)⁻¹ ^ k') * ∑ β ∈ Sβ, _
      ≤ ((J₀ : ℝ)⁻¹ ^ k') * ∑ _β ∈ Sβ, ((J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s) * C_tot * (coarseMeshDiam hl hJ₀) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_β) (by positivity)
    _ = (((J₀ : ℝ)⁻¹ ^ k') * ((J₀ : ℝ) ^ (V.card - 1) * (J₀ : ℝ) ^ (∑ s : Fin V.card, gapLen V s))) *
          (C_tot * (coarseMeshDiam hl hJ₀) ^ 2) := by
        rw [Finset.sum_const, hSβ_card, nsmul_eq_mul, Nat.cast_pow]; ring
    _ = C_tot * (coarseMeshDiam hl hJ₀) ^ 2 := by rw [hcanc, one_mul]

/-- `singleBlockCactus k` evaluates `cactusArrayVal` to `normCumulantArray (k + 1)`. -/
theorem cactusArrayVal_singleBlock {J₀ : ℕ} (m : List (Fin J₀) → ℂ) (k : ℕ) (αs : Fin (k + 1) → Fin J₀) :
    cactusArrayVal J₀ m (singleBlockCactus k) αs = normCumulantArray J₀ m (k + 1) αs := by
  simp only [singleBlockCactus, cactusArrayVal]
  have hprod1 : (∏ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
      if hpos : 0 < gapLen (Finset.univ : Finset (Fin (k + 1))) s then
        normEqFactor J₀ αs (gapLeftIdx Finset.univ s hpos) (gapRightIdx (Nat.succ_pos k) Finset.univ s) *
        cactusArrayVal J₀ m (cast (by rw [gapLen_univ s]) RootedCactus.empty) (gapSubword Finset.univ αs s)
      else 1) = 1 := Finset.prod_eq_one fun s _ => by simp [gapLen_univ s]
  rw [hprod1, mul_one]
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  have hcast : ∀ (n : ℕ) (hn : n = k + 1) (β : Fin n → Fin J₀),
      (∀ i : Fin n, β i = αs (i.cast hn)) →
      normCumulantArray J₀ m n β = normCumulantArray J₀ m (k + 1) αs := by
    intro n hn β hβ; subst hn; congr 1; funext i; exact hβ i
  exact hcast _ hcard _ fun i => by unfold outerBlockLabels; congr 1; exact Fin.ext (outerIdx_univ i)

/-- `singleBlockCactus k` evaluates `nativeCactusCellArray` to `nativeCumulantCellAvg (k + 1)`. -/
theorem nativeCactusCellArray_singleBlock {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (k : ℕ) (αs : Fin (k + 1) → Fin J₀) :
    nativeCactusCellArray hl hJ₀ (singleBlockCactus k) αs = nativeCumulantCellAvg hl hJ₀ (k + 1) αs := by
  unfold singleBlockCactus
  rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ Finset.univ (Finset.mem_univ _) _ αs]
  have hprod1 : (∏ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
      if hpos : 0 < gapLen (Finset.univ : Finset (Fin (k + 1))) s then
        if αs (gapLeftIdx Finset.univ s hpos) = αs (gapRightIdx (Nat.succ_pos k) Finset.univ s) then (J₀ : ℝ) else 0
      else 1) = 1 := Finset.prod_eq_one fun s _ => by simp [gapLen_univ s]
  have hprod2 : (fun xs : Fin (Finset.univ : Finset (Fin (k + 1))).card → ℝ =>
      nativeQCumulantDensity hl xs *
        ∏ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
          if 0 < gapLen (Finset.univ : Finset (Fin (k + 1))) (finCycPrev s) then
            nativeCactusSmoothFn hl hJ₀ (cast (by rw [gapLen_univ _]) RootedCactus.empty)
              (gapSubword Finset.univ αs (finCycPrev s)) (xs s)
          else 1) = nativeQCumulantDensity hl := by
    funext xs
    rw [Finset.prod_eq_one fun s _ => by simp [gapLen_univ _], mul_one]
  rw [hprod1, Complex.ofReal_one, one_mul, hprod2]
  unfold cellPiAvg nativeCumulantCellAvg
  rw [if_neg (Nat.succ_ne_zero k)]
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  let eC : (Fin (Finset.univ : Finset (Fin (k + 1))).card → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ) (finCongr hcard)
  have hmpC : MeasurePreserving eC
      (Measure.pi fun _ : Fin (Finset.univ : Finset (Fin (k + 1))).card => (qLaw hl : Measure ℝ))
      (Measure.pi fun _ : Fin (k + 1) => (qLaw hl : Measure ℝ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => (qLaw hl : Measure ℝ)) (finCongr hcard)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hIeq : (∫ xs : Fin (Finset.univ : Finset (Fin (k + 1))).card → ℝ,
        (∏ s : Fin (Finset.univ : Finset (Fin (k + 1))).card, coarseCellInd hl hJ₀ (outerBlockLabels Finset.univ αs s) (xs s)) *
          nativeQCumulantDensity hl xs
        ∂(Measure.pi fun _ : Fin (Finset.univ : Finset (Fin (k + 1))).card => (qLaw hl : Measure ℝ))) =
      ∫ xs : Fin (k + 1) → ℝ,
        nativeQCumulantDensity hl xs * ∏ i : Fin (k + 1), coarseCellInd hl hJ₀ (αs i) (xs i)
        ∂(Measure.pi fun _ : Fin (k + 1) => (qLaw hl : Measure ℝ)) := by
    rw [← hmpC.integral_comp' (fun xs => nativeQCumulantDensity hl xs * ∏ i : Fin (k + 1), coarseCellInd hl hJ₀ (αs i) (xs i))]
    refine integral_congr_ae (Eventually.of_forall fun xs => ?_)
    have hval : ∀ i : Fin (Finset.univ : Finset (Fin (k + 1))).card, eC xs (i.cast hcard) = xs i := fun i =>
      Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => ℝ) (finCongr hcard) xs i
    have hc_eq : nativeQCumulantDensity hl xs = nativeQCumulantDensity hl (eC xs) := by
      have hgen : ∀ (n : ℕ) (hn : n = k + 1) (x1 : Fin n → ℝ) (x2 : Fin (k + 1) → ℝ),
          (∀ i : Fin n, x2 (i.cast hn) = x1 i) → nativeQCumulantDensity hl x1 = nativeQCumulantDensity hl x2 := by
        intro n hn x1 x2 hx; subst hn; congr 1; funext i; exact (hx i).symm
      exact hgen _ hcard xs (eC xs) hval
    have hprod_ind : (∏ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
          coarseCellInd hl hJ₀ (outerBlockLabels Finset.univ αs s) (xs s)) =
        ∏ i : Fin (k + 1), coarseCellInd hl hJ₀ (αs i) (eC xs i) := by
      refine Fintype.prod_equiv (finCongr hcard) _ _ fun s => ?_
      have hout : outerBlockLabels Finset.univ αs s = αs (s.cast hcard) := by
        unfold outerBlockLabels; congr 1; exact Fin.ext (outerIdx_univ s)
      rw [hout, finCongr_apply, hval s]
    dsimp only; rw [hc_eq, hprod_ind, mul_comm]
  exact congrArg Complex.ofReal (congrArg₂ (· * ·) (congrArg ((J₀ : ℝ) ^ ·) hcard) hIeq)

/-- Uniform `supSliceL1` bound on `nativeCactusCellArray hl hJ₀ T` (independent of `J₀`) for every `k ≥ 1`. -/
theorem nativeCactusCellArray_supSliceL1_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : 0 < k)
    (T : RootedCactus k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      supSliceL1 hJ₀ (nativeCactusCellArray hl hJ₀ T) ≤ M := by
  obtain ⟨M, _, hM, _, hspec⟩ := nativeCactusSmoothFn_slice_bounds hl hk T
  refine ⟨M, hM, fun {J₀} hJ₀ => ?_⟩
  have hJ₀pos : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  rw [supSliceL1_le_iff]
  intro α₀
  unfold sliceL1
  let Sα₀ : Finset (Fin k → Fin J₀) := Finset.univ.filter (fun αs : Fin k → Fin J₀ => αs ⟨0, hk⟩ = α₀)
  have hfilt_eq : Finset.univ.filter (fun αs : Fin k → Fin J₀ => ∀ hk' : 0 < k, αs ⟨0, hk'⟩ = α₀) = Sα₀ := by
    ext αs; simp [Sα₀, hk]
  rw [hfilt_eq]
  have hterm : ∀ αs ∈ Sα₀,
      ‖nativeCactusCellArray hl hJ₀ T αs‖ ≤
        cellProbAvg hl hJ₀ α₀ (fun x => |nativeCactusSmoothFn hl hJ₀ T αs x|) := by
    intro αs hαs
    have h0 : αs ⟨0, hk⟩ = α₀ := (Finset.mem_filter.mp hαs).2
    rw [nativeCactusCellArray_eq_cellProbAvg hl hJ₀ hk T αs, h0, Complex.norm_real, Real.norm_eq_abs]
    unfold cellProbAvg
    rw [abs_mul, abs_of_pos hJ₀pos]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_) hJ₀pos.le
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α₀ x).1]
  have hsum_int : (∑ αs ∈ Sα₀,
        cellProbAvg hl hJ₀ α₀ (fun x => |nativeCactusSmoothFn hl hJ₀ T αs x|)) =
      cellProbAvg hl hJ₀ α₀ (fun x =>
        ∑ αs ∈ Sα₀, |nativeCactusSmoothFn hl hJ₀ T αs x|) := by
    unfold cellProbAvg
    rw [← Finset.mul_sum, ← integral_finset_sum]
    · congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [Finset.mul_sum])
    · intro αs _
      have hms : MeasurableSet I := measurableSet_Icc
      have hsm_m : AEStronglyMeasurable (fun x => |nativeCactusSmoothFn hl hJ₀ T αs x|) (qLaw hl : Measure ℝ) :=
        ((aestronglyMeasurable_indicator_iff hms).mpr (((hspec hJ₀).1 αs).abs.aestronglyMeasurable hms)).congr
          ((qLaw_ae_mem_Icc hl).mono fun x hx => Set.indicator_of_mem hx _)
      refine (integrable_const ((J₀ : ℝ) ^ (k - 1) * M)).mono'
        ((coarseCellInd_measurable hl hJ₀ α₀).aestronglyMeasurable.mul hsm_m)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; unfold coarseCellInd Set.indicator
      by_cases hx : x ∈ coarseCellSet hl hJ₀ α₀
      · simp only [hx, ↓reduceIte, one_mul, abs_abs]
        exact (hspec hJ₀).2.1 αs x ⟨le_trans (coarseEndpoint_mem hl hJ₀ α₀.val α₀.isLt.le).1 hx.1.le,
          le_trans hx.2 (coarseEndpoint_mem hl hJ₀ (α₀.val + 1) α₀.isLt).2⟩
      · simp only [hx, ↓reduceIte, zero_mul, abs_zero]; positivity
  have hsum_m : AEStronglyMeasurable (fun x =>
      ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ Sα₀, |nativeCactusSmoothFn hl hJ₀ T αs x|) (qLaw hl : Measure ℝ) :=
    aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum Sα₀ fun αs _ =>
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (((hspec hJ₀).1 αs).abs.aestronglyMeasurable measurableSet_Icc)).congr
        ((qLaw_ae_mem_Icc hl).mono fun x hx => Set.indicator_of_mem hx _))
  calc ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ Sα₀, ‖nativeCactusCellArray hl hJ₀ T αs‖
      ≤ ((J₀ : ℝ)⁻¹ ^ (k - 1)) * cellProbAvg hl hJ₀ α₀ (fun x =>
          ∑ αs ∈ Sα₀, |nativeCactusSmoothFn hl hJ₀ T αs x|) := by
        rw [← hsum_int]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = cellProbAvg hl hJ₀ α₀ (fun x =>
          ((J₀ : ℝ)⁻¹ ^ (k - 1)) * ∑ αs ∈ Sα₀, |nativeCactusSmoothFn hl hJ₀ T αs x|) := by
        unfold cellProbAvg; rw [mul_left_comm, ← integral_const_mul]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ ≤ M := (le_abs_self _).trans (cellProbAvg_abs_le hl hJ₀ α₀ hM hsum_m fun x hx => by
          rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
          exact (hspec hJ₀).2.2.1 α₀ x ⟨le_trans (coarseEndpoint_mem hl hJ₀ α₀.val α₀.isLt.le).1 hx.1.le,
            le_trans hx.2 (coarseEndpoint_mem hl hJ₀ (α₀.val + 1) α₀.isLt).2⟩)

/-- **Master `O(d₀²)` strong induction:** for every `k ≥ 1`,
(1) `supSliceL1 (normCumulantArray k - nativeCumulantCellAvg k) ≤ C_κ * d₀²`,
(2) `supSliceL1 (cactusArrayVal T - nativeCactusCellArray T) ≤ C_T * d₀²` for EVERY `T : RootedCactus k`,
(3) `supSliceL1 (cactusArrayVal T) ≤ M_T` uniformly in `J₀` for EVERY `T : RootedCactus k`! -/
theorem normCumulantArray_and_cactus_sub_native_supSliceL1_le {lam : ℝ} (hl : 0 < lam) :
    ∀ (k : ℕ), 0 < k →
      (∃ Cκ : ℝ, 0 ≤ Cκ ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
        supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs -
          nativeCumulantCellAvg hl hJ₀ k αs) ≤ Cκ * (coarseMeshDiam hl hJ₀) ^ 2) ∧
      (∀ T : RootedCactus k, ∃ CT MT : ℝ, 0 ≤ CT ∧ 0 ≤ MT ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
        supSliceL1 hJ₀ (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs -
          nativeCactusCellArray hl hJ₀ T αs) ≤ CT * (coarseMeshDiam hl hJ₀) ^ 2 ∧
        supSliceL1 hJ₀ (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T) ≤ MT) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => omega
    | succ k' =>
      have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
      have hd₀_le_2a : ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀), coarseMeshDiam hl hJ₀ ≤ 2 * bohrRawRadius lam := by
        intro J₀ hJ₀
        unfold coarseMeshDiam
        rw [Finset.sup'_le_iff]
        intro α _
        rw [width_eq_coarseEndpoint_sub hl hJ₀ α]
        have h1 := coarseEndpoint_mem hl hJ₀ α.val α.isLt.le
        have h2 := coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt
        linarith [h1.1, h2.2]
      -- Step 1: Bound EVERY non-single-block cactus `T ≠ singleBlockCactus k'`!
      have hnon_single : ∀ T : RootedCactus (k' + 1), T ≠ singleBlockCactus k' →
          ∃ CT : ℝ, 0 ≤ CT ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
            supSliceL1 hJ₀ (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs -
              nativeCactusCellArray hl hJ₀ T αs) ≤ CT * (coarseMeshDiam hl hJ₀) ^ 2 := by
        intro T hTne
        cases T with
        | @node _ V h0 children =>
          have hVne : V ≠ Finset.univ := by
            intro hV
            apply hTne; subst hV
            unfold singleBlockCactus; congr 1; funext s
            have hzero_eq : ∀ (n : ℕ) (hn : n = 0) (T1 : RootedCactus n),
                T1 = cast (by rw [hn]) RootedCactus.empty := fun n hn T1 => by
              subst hn; cases T1; rfl
            exact hzero_eq _ (gapLen_univ s) (children s)
          have hVlt : V.card < k' + 1 := by
            have hlt : V.card < (Finset.univ : Finset (Fin (k' + 1))).card :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne)
            simpa using hlt
          have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
          obtain ⟨CκV, hCκV_nn, hCκV⟩ := (ih V.card hVlt hVpos).1
          obtain ⟨MV_nat, hMV_nat_nn, hMV_nat⟩ :=
            nativeCactusCellArray_supSliceL1_le hl (Nat.succ_pos (V.card - 1)) (singleBlockCactus (V.card - 1))
          have hMV_cell : ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
              supSliceL1 hJ₀ (nativeCumulantCellAvg hl hJ₀ V.card) ≤ MV_nat := by
            intro J₀ hJ₀
            have hcast : ∀ (n : ℕ) (hn : 0 < n),
                supSliceL1 hJ₀ (nativeCactusCellArray hl hJ₀ (singleBlockCactus (n - 1))) ≤ MV_nat →
                supSliceL1 hJ₀ (nativeCumulantCellAvg hl hJ₀ n) ≤ MV_nat := by
              intro n hn hle
              cases n with
              | zero => omega
              | succ m =>
                have hle' : supSliceL1 hJ₀ (nativeCactusCellArray hl hJ₀ (singleBlockCactus m)) ≤ MV_nat := hle
                have heq : nativeCumulantCellAvg hl hJ₀ (m + 1) =
                    nativeCactusCellArray hl hJ₀ (singleBlockCactus m) :=
                  funext fun αs => (nativeCactusCellArray_singleBlock hl hJ₀ m αs).symm
                rw [heq]; exact hle'
            exact hcast V.card hVpos (hMV_nat hJ₀)
          -- Extract IH bounds for every nonempty gap `s : Fin V.card`!
          have hgap_ex : ∀ s : Fin V.card, ∃ Cs Ms : ℝ, 0 ≤ Cs ∧ 0 ≤ Ms ∧
              ∀ (hpos : 0 < gapLen V s) {J₀ : ℕ} (hJ₀ : 0 < J₀),
                supSliceL1 hJ₀ (fun γ => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) γ -
                  nativeCactusCellArray hl hJ₀ (children s) γ) ≤ Cs * (coarseMeshDiam hl hJ₀) ^ 2 ∧
                supSliceL1 hJ₀ (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s)) ≤ Ms ∧
                supSliceL1 hJ₀ (nativeCactusCellArray hl hJ₀ (children s)) ≤ Ms := by
            intro s
            by_cases hpos : 0 < gapLen V s
            · obtain ⟨Cs, M1, hCs, hM1, h1⟩ := (ih (gapLen V s) (gapLen_lt V s) hpos).2 (children s)
              obtain ⟨M2, hM2, h2⟩ := nativeCactusCellArray_supSliceL1_le hl hpos (children s)
              exact ⟨Cs, max M1 M2, hCs, le_trans hM1 (le_max_left _ _), fun _ _ hJ₀ =>
                ⟨(h1 hJ₀).1, (h1 hJ₀).2.trans (le_max_left _ _), (h2 hJ₀).trans (le_max_right _ _)⟩⟩
            · exact ⟨0, 1, le_rfl, zero_le_one, fun h => absurd h hpos⟩
          choose Cg Mg hCg_nn hMg_nn hgap_spec using hgap_ex
          obtain ⟨C_cov, hC_cov_nn, hC_cov⟩ := nativeCactusCellArray_sub_treeProd_supSliceL1_le hl V h0 children
          let C_tree : ℝ := CκV * (∏ s : Fin V.card, if 0 < gapLen V s then Mg s else 1) +
            MV_nat * ∑ t : Fin V.card, if 0 < gapLen V t then
              Cg t * ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then Mg s else 1 else 0
          have hC_tree_nn : 0 ≤ C_tree := add_nonneg
            (mul_nonneg hCκV_nn (Finset.prod_nonneg fun s _ => by split_ifs; exact hMg_nn s; exact zero_le_one))
            (mul_nonneg hMV_nat_nn (Finset.sum_nonneg fun t _ => by
              split_ifs; exact mul_nonneg (hCg_nn t) (Finset.prod_nonneg fun s _ => by split_ifs; exact hMg_nn s; exact zero_le_one)
              exact le_rfl))
          refine ⟨C_tree + C_cov, add_nonneg hC_tree_nn hC_cov_nn, fun {J₀} hJ₀ => ?_⟩
          have hsplit_arr : (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (.node V h0 children) αs -
                nativeCactusCellArray hl hJ₀ (.node V h0 children) αs) =
              fun αs => (treeProd V (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) V.card)
                  (fun s => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s)) αs -
                treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
                  (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs) +
                (treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
                  (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs -
                nativeCactusCellArray hl hJ₀ (.node V h0 children) αs) := by
            funext αs; simp only [cactusArrayVal, treeProd]; ring
          rw [hsplit_arr]
          refine (supSliceL1_add_le hJ₀ _ _).trans ?_
          have h1 := supSliceL1_treeProd_sub_le hJ₀ V h0
            (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) V.card)
            (nativeCumulantCellAvg hl hJ₀ V.card)
            (fun s => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s))
            (fun s => nativeCactusCellArray hl hJ₀ (children s))
            MV_nat (hMV_cell hJ₀) Mg (fun s hpos => (hgap_spec s hpos hJ₀).2.1)
            (fun s hpos => (hgap_spec s hpos hJ₀).2.2) hMg_nn
          have h1' : supSliceL1 hJ₀ (fun αs =>
                treeProd V (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) V.card)
                  (fun s => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s)) αs -
                treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
                  (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs) ≤
              C_tree * (coarseMeshDiam hl hJ₀) ^ 2 := by
            refine h1.trans ?_
            have hd2_nn : 0 ≤ (coarseMeshDiam hl hJ₀) ^ 2 := sq_nonneg _
            calc supSliceL1 hJ₀ _ * (∏ s : Fin V.card, if 0 < gapLen V s then Mg s else 1) +
                  MV_nat * ∑ t : Fin V.card, _
                ≤ (CκV * (coarseMeshDiam hl hJ₀) ^ 2) * (∏ s : Fin V.card, if 0 < gapLen V s then Mg s else 1) +
                  MV_nat * ∑ t : Fin V.card, (if 0 < gapLen V t then
                    (Cg t * (coarseMeshDiam hl hJ₀) ^ 2) *
                      ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then Mg s else 1 else 0) := by
                  refine add_le_add
                    (mul_le_mul_of_nonneg_right (hCκV hJ₀)
                      (Finset.prod_nonneg fun s _ => by split_ifs; exact hMg_nn s; exact zero_le_one))
                    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hMV_nat_nn)
                  split_ifs with hpos
                  · exact mul_le_mul_of_nonneg_right (hgap_spec t hpos hJ₀).1
                      (Finset.prod_nonneg fun s _ => by split_ifs; exact hMg_nn s; exact zero_le_one)
                  · exact le_rfl
              _ = C_tree * (coarseMeshDiam hl hJ₀) ^ 2 := by
                  dsimp only [C_tree]
                  have hsum_eq : (∑ t : Fin V.card, if 0 < gapLen V t then
                        (Cg t * (coarseMeshDiam hl hJ₀) ^ 2) *
                          ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then Mg s else 1 else 0) =
                      (∑ t : Fin V.card, if 0 < gapLen V t then
                        Cg t * ∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then Mg s else 1 else 0) *
                      (coarseMeshDiam hl hJ₀) ^ 2 := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
                  rw [hsum_eq]; ring
          have h2 : supSliceL1 hJ₀ (fun αs =>
                treeProd V (nativeCumulantCellAvg hl hJ₀ V.card)
                  (fun s => nativeCactusCellArray hl hJ₀ (children s)) αs -
                nativeCactusCellArray hl hJ₀ (.node V h0 children) αs) ≤
              C_cov * (coarseMeshDiam hl hJ₀) ^ 2 := by
            rw [supSliceL1_sub_comm]; exact hC_cov hJ₀
          calc _ ≤ C_tree * (coarseMeshDiam hl hJ₀) ^ 2 + C_cov * (coarseMeshDiam hl hJ₀) ^ 2 := add_le_add h1' h2
            _ = (C_tree + C_cov) * (coarseMeshDiam hl hJ₀) ^ 2 := by ring
      -- Step 2: Subtract the two exact moment-sum identities to deduce `normCumulantArray (k' + 1) - nativeCumulantCellAvg (k' + 1)`!
      let S_other : Finset (RootedCactus (k' + 1)) := Finset.univ.erase (singleBlockCactus k')
      have hC_other_ex : ∀ T : RootedCactus (k' + 1), ∃ C : ℝ, 0 ≤ C ∧
          (T ≠ singleBlockCactus k' → ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
            supSliceL1 hJ₀ (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs -
              nativeCactusCellArray hl hJ₀ T αs) ≤ C * (coarseMeshDiam hl hJ₀) ^ 2) := by
        intro T
        by_cases hT : T = singleBlockCactus k'
        · exact ⟨0, le_rfl, fun h => absurd hT h⟩
        · obtain ⟨C, hC, hspec⟩ := hnon_single T hT
          exact ⟨C, hC, fun _ _ hJ₀ => hspec hJ₀⟩
      choose C_other hC_other_nn hC_other_spec using hC_other_ex
      let Cκ_top : ℝ := ∑ T ∈ S_other, C_other T
      have hCκ_top_nn : 0 ≤ Cκ_top := Finset.sum_nonneg fun T _ => hC_other_nn T
      have hκ_top : ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
          supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) αs -
            nativeCumulantCellAvg hl hJ₀ (k' + 1) αs) ≤ Cκ_top * (coarseMeshDiam hl hJ₀) ^ 2 := by
        intro J₀ hJ₀
        have hdiff_eq : (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) αs -
              nativeCumulantCellAvg hl hJ₀ (k' + 1) αs) =
            fun αs => ∑ T ∈ S_other, (nativeCactusCellArray hl hJ₀ T αs -
              cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs) := by
          funext αs
          have h1 := sum_cactusArrayVal_eq_normMomentArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) (Nat.succ_pos k') αs
          have h2 := sum_nativeCactusCellArray_eq_normMomentArray hl hJ₀ αs
          have heq : (∑ T : RootedCactus (k' + 1), cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs) =
              ∑ T : RootedCactus (k' + 1), nativeCactusCellArray hl hJ₀ T αs := h1.trans h2.symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (singleBlockCactus k')),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (singleBlockCactus k')),
              cactusArrayVal_singleBlock, nativeCactusCellArray_singleBlock hl hJ₀] at heq
          rw [Finset.sum_sub_distrib]
          exact eq_sub_of_add_eq (by
            have : normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) αs +
                ∑ T ∈ S_other, cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs =
                nativeCumulantCellAvg hl hJ₀ (k' + 1) αs +
                ∑ T ∈ S_other, nativeCactusCellArray hl hJ₀ T αs := heq
            linear_combination this)
        rw [hdiff_eq]
        refine (supSliceL1_finset_sum_le hJ₀ S_other _).trans ?_
        calc ∑ T ∈ S_other, supSliceL1 hJ₀ (fun αs => nativeCactusCellArray hl hJ₀ T αs -
                cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs)
            ≤ ∑ T ∈ S_other, C_other T * (coarseMeshDiam hl hJ₀) ^ 2 := by
              refine Finset.sum_le_sum fun T hT => ?_
              rw [supSliceL1_sub_comm]
              exact hC_other_spec T (Finset.ne_of_mem_erase hT) hJ₀
          _ = Cκ_top * (coarseMeshDiam hl hJ₀) ^ 2 := by rw [← Finset.sum_mul]
      refine ⟨⟨Cκ_top, hCκ_top_nn, fun hJ₀ => hκ_top hJ₀⟩, fun T => ?_⟩
      obtain ⟨M_nat, hM_nat_nn, hM_nat⟩ := nativeCactusCellArray_supSliceL1_le hl (Nat.succ_pos k') T
      by_cases hT : T = singleBlockCactus k'
      · subst hT
        refine ⟨Cκ_top, M_nat + Cκ_top * (2 * bohrRawRadius lam) ^ 2, hCκ_top_nn, by positivity, fun {J₀} hJ₀ => ?_⟩
        have hdiff : supSliceL1 hJ₀ (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (singleBlockCactus k') αs -
              nativeCactusCellArray hl hJ₀ (singleBlockCactus k') αs) ≤ Cκ_top * (coarseMeshDiam hl hJ₀) ^ 2 := by
          have heq : (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (singleBlockCactus k') αs -
                nativeCactusCellArray hl hJ₀ (singleBlockCactus k') αs) =
              fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) αs -
                nativeCumulantCellAvg hl hJ₀ (k' + 1) αs := by
            funext αs; rw [cactusArrayVal_singleBlock, nativeCactusCellArray_singleBlock hl hJ₀]
          rw [heq]; exact hκ_top hJ₀
        refine ⟨hdiff, ?_⟩
        have hrew : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (singleBlockCactus k') =
            fun αs => nativeCactusCellArray hl hJ₀ (singleBlockCactus k') αs +
              (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (singleBlockCactus k') αs -
                nativeCactusCellArray hl hJ₀ (singleBlockCactus k') αs) := by funext αs; ring
        rw [hrew]
        refine (supSliceL1_add_le hJ₀ _ _).trans (add_le_add (hM_nat hJ₀) (hdiff.trans ?_))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coarseMeshDiam_nonneg hl hJ₀) (hd₀_le_2a hJ₀) 2) hCκ_top_nn
      · obtain ⟨CT, hCT_nn, hCT⟩ := hnon_single T hT
        refine ⟨CT, M_nat + CT * (2 * bohrRawRadius lam) ^ 2, hCT_nn, by positivity, fun {J₀} hJ₀ => ?_⟩
        refine ⟨hCT hJ₀, ?_⟩
        have hrew : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T =
            fun αs => nativeCactusCellArray hl hJ₀ T αs +
              (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs) := by
          funext αs; ring
        rw [hrew]
        refine (supSliceL1_add_le hJ₀ _ _).trans (add_le_add (hM_nat hJ₀) ((hCT hJ₀).trans ?_))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coarseMeshDiam_nonneg hl hJ₀) (hd₀_le_2a hJ₀) 2) hCT_nn

/-- Individual `O(d₀²)` `supSliceL1` convergence of `cactusArrayVal T` to `nativeCactusCellArray T`. -/
theorem cactusArrayVal_sub_nativeCactusCellArray_supSliceL1_le {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (hk : 0 < k) (T : RootedCactus k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      supSliceL1 hJ₀ (fun αs => cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs -
        nativeCactusCellArray hl hJ₀ T αs) ≤ C * (coarseMeshDiam hl hJ₀) ^ 2 := by
  obtain ⟨CT, _, hCT, _, hspec⟩ := (normCumulantArray_and_cactus_sub_native_supSliceL1_le hl k hk).2 T
  exact ⟨CT, hCT, fun hJ₀ => (hspec hJ₀).1⟩

/-- Individual `O(d₀²)` `supSliceL1` convergence of `normCumulantArray k` to `nativeCumulantCellAvg k`. -/
theorem normCumulantArray_sub_nativeCumulantCellAvg_supSliceL1_le {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs -
        nativeCumulantCellAvg hl hJ₀ k αs) ≤ C * (coarseMeshDiam hl hJ₀) ^ 2 :=
  (normCumulantArray_and_cactus_sub_native_supSliceL1_le hl k hk).1

end CoarseNativeCactusBounds

/-! ### Section 4: Individual `H^{-37}` Rooted-Cactus Weak Bounds, Pinched Bounds, and Exact Schedule Compatibility (Q6 Transfer #1) -/

section IndividualCactusWeakBounds

/-- Almost every point under `qLaw hl` lies in the half-open support `(-a_λ, a_λ]`. -/
theorem qLaw_ae_mem_Ioc {lam : ℝ} (hl : 0 < lam) :
    ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  let μ : Measure ℝ := qLaw hl
  let c0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hset : coarseCellSet hl Nat.one_pos c0 = Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    unfold coarseCellSet
    rw [coarseEndpoint_zero, coarseEndpoint_top]
  have hint_ind : ∫ x, coarseCellInd hl Nat.one_pos c0 x ∂μ = 1 := by
    simpa using integral_coarseCellInd hl Nat.one_pos c0
  have hint1 : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp [μ]
  have hf_int : Integrable (fun x => (1 : ℝ) - coarseCellInd hl Nat.one_pos c0 x) μ :=
    (integrable_const 1).sub
      ((integrable_const 1).mono' (coarseCellInd_measurable hl Nat.one_pos c0).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (coarseCellInd_bounds hl Nat.one_pos c0 x).1]
          exact (coarseCellInd_bounds hl Nat.one_pos c0 x).2))
  have hf_nn : 0 ≤ᵐ[μ] fun x => (1 : ℝ) - coarseCellInd hl Nat.one_pos c0 x :=
    Eventually.of_forall fun x => sub_nonneg.mpr (coarseCellInd_bounds hl Nat.one_pos c0 x).2
  have hf_zero : ∫ x, ((1 : ℝ) - coarseCellInd hl Nat.one_pos c0 x) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1)
      ((integrable_const 1).mono' (coarseCellInd_measurable hl Nat.one_pos c0).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (coarseCellInd_bounds hl Nat.one_pos c0 x).1]
          exact (coarseCellInd_bounds hl Nat.one_pos c0 x).2)),
      hint1, hint_ind, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hf_zero
  refine hae.mono fun x hx => ?_
  dsimp only [Pi.zero_apply] at hx
  have hind1 : coarseCellInd hl Nat.one_pos c0 x = 1 := by linarith
  by_contra hnot
  have h0 : coarseCellInd hl Nat.one_pos c0 x = 0 := by
    unfold coarseCellInd Set.indicator
    rw [if_neg (by rwa [hset])]
  linarith

private theorem ae_pi_mem_Ioc {lam : ℝ} (hl : 0 < lam) (m : ℕ) :
    ∀ᵐ ys ∂(Measure.pi fun _ : Fin m => (qLaw hl : Measure ℝ)),
      ∀ i : Fin m, ys i ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  ae_all_iff.mpr fun i =>
    (MeasureTheory.measurePreserving_eval (fun _ : Fin m => (qLaw hl : Measure ℝ)) i).quasiMeasurePreserving.ae
      (qLaw_ae_mem_Ioc hl)

/-- Every point `x ∈ (-a_λ, a_λ]` belongs to a unique coarse quantile cell `coarseCellSet hl hJ₀ α`. -/
theorem exists_mem_coarseCellSet_of_mem_Ioc {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {x : ℝ} (hx : x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    ∃ α : Fin J₀, x ∈ coarseCellSet hl hJ₀ α := by
  have h1 : coarseEndpoint hl hJ₀ 0 (Nat.zero_le J₀) < x := by
    rw [coarseEndpoint_zero]; exact hx.1
  have h2 : x ≤ coarseEndpoint hl hJ₀ J₀ le_rfl := by
    rw [coarseEndpoint_top]; exact hx.2
  have hex : ∃ m : ℕ, ∃ hm : m ≤ J₀, x ≤ coarseEndpoint hl hJ₀ m hm := ⟨J₀, le_rfl, h2⟩
  let m₀ := Nat.find (show ∃ m : ℕ, ∃ hm : m ≤ J₀, x ≤ coarseEndpoint hl hJ₀ m hm from hex)
  obtain ⟨hm₀_le, hx_le⟩ := Nat.find_spec (show ∃ m : ℕ, ∃ hm : m ≤ J₀, x ≤ coarseEndpoint hl hJ₀ m hm from hex)
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hx_le0 : x ≤ coarseEndpoint hl hJ₀ 0 (Nat.zero_le J₀) := by
      have hc : coarseEndpoint hl hJ₀ m₀ hm₀_le = coarseEndpoint hl hJ₀ 0 (Nat.zero_le J₀) := by
        congr 1
      rwa [← hc]
    linarith
  let α : Fin J₀ := ⟨m₀ - 1, by omega⟩
  have hlt : coarseEndpoint hl hJ₀ α.val α.isLt.le < x := by
    by_contra hle; push_neg at hle
    have := Nat.find_min (show ∃ m : ℕ, ∃ hm : m ≤ J₀, x ≤ coarseEndpoint hl hJ₀ m hm from hex)
      (show m₀ - 1 < m₀ by omega)
    exact this ⟨α.isLt.le, hle⟩
  refine ⟨α, hlt, ?_⟩
  have heq : α.val + 1 = m₀ := by dsimp only [α]; omega
  have hcast : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt = coarseEndpoint hl hJ₀ m₀ hm₀_le := by
    congr 1
  rw [hcast]
  exact hx_le

/-- Piecewise-constant coarse cell average of `f : SingleTest lam` on `ℝ`. -/
def coarseStepAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (f : SingleTest lam) (x : ℝ) : ℝ :=
  ∑ α : Fin J₀, coarseCellAvg hl hJ₀ f α * coarseCellInd hl hJ₀ α x

theorem coarseStepAvg_measurable {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (f : SingleTest lam) :
    Measurable (coarseStepAvg hl hJ₀ f) :=
  Finset.measurable_sum Finset.univ fun α _ =>
    measurable_const.mul (coarseCellInd_measurable hl hJ₀ α)

theorem coarseStepAvg_eq_on_cell {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (f : SingleTest lam) (α : Fin J₀) {x : ℝ} (hx : x ∈ coarseCellSet hl hJ₀ α) :
    coarseStepAvg hl hJ₀ f x = coarseCellAvg hl hJ₀ f α := by
  unfold coarseStepAvg
  rw [Finset.sum_eq_single α]
  · unfold coarseCellInd Set.indicator; simp [hx]
  · intro β _ hne
    have hnot : x ∉ coarseCellSet hl hJ₀ β := fun hβ =>
      Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hne.symm) hx hβ
    unfold coarseCellInd Set.indicator; simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ α) hnot

theorem coarseStepAvg_abs_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (f : SingleTest lam) {x : ℝ} (hx : x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |coarseStepAvg hl hJ₀ f x| ≤ ‖f‖ := by
  obtain ⟨α, hα⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
  rw [coarseStepAvg_eq_on_cell hl hJ₀ f α hα]
  exact coarseCellAvg_abs_le hl hJ₀ f α

theorem orthoQHermite_sub_coarseStepAvg_le {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |orthoQHermite lam n x - coarseStepAvg hl hJ₀ (qHermiteBasis hl n) x| ≤
      ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * canonicalHeatPochhammer lam ^ 3)⁻¹ *
        coarseMeshDiam hl hJ₀ := by
  obtain ⟨α, hα⟩ := exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx
  rw [coarseStepAvg_eq_on_cell hl hJ₀ (qHermiteBasis hl n) α hα]
  have hxI : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := ⟨hx.1.le, hx.2⟩
  let pt : Cell lam := ⟨x, hxI⟩
  have hpt : orthoQHermite lam n x = qHermiteBasis hl n pt := orthoQHermite_eq_qHermiteBasis hl n pt
  rw [hpt]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hd_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
  refine coarseCellAvg_sub_le hl hJ₀ (qHermiteBasis hl n) α (by positivity) fun y hy => ?_
  have hyI : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ⟨(coarseEndpoint_mem hl hJ₀ α.val α.isLt.le).1.trans hy.1,
      hy.2.trans (coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt).2⟩
  have hpt_y : qHermiteBasis hl n (SourceLimit.point hl y) = orthoQHermite lam n y := by
    have h1 := orthoQHermite_eq_qHermiteBasis hl n (SourceLimit.point hl y)
    have hp : (SourceLimit.point hl y).val = y := by
      simp only [SourceLimit.point, Set.projIcc_of_mem _ hyI]
    rw [hp] at h1; exact h1.symm
  rw [← hpt, hpt_y]
  have hdist : |x - y| ≤ coarseMeshDiam hl hJ₀ := by
    have hwidth : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt - coarseEndpoint hl hJ₀ α.val α.isLt.le ≤
        coarseMeshDiam hl hJ₀ := by
      rw [← width_eq_coarseEndpoint_sub hl hJ₀ α]
      exact width_le_coarseMeshDiam hl hJ₀ α
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2, hy.1, hy.2, hwidth]
  exact (orthoQHermite_lipschitz hl n hxI hyI).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- Recursive `L^∞` envelope constant for `nativeCactusCondFn hl (nativeQCumulantDensity hl) T`. -/
def nativeCactusBoundConst {lam : ℝ} (hl : 0 < lam) : {k : ℕ} → RootedCactus k → ℝ
  | 0, .empty => 1
  | _ + 1, .node V _h0 children =>
      (nativeQCumulant_chebRep hl V.card).norm *
        ∏ s : Fin V.card,
          have _hlt : gapLen V (finCycPrev s) < _ + 1 := gapLen_lt V (finCycPrev s)
          nativeCactusBoundConst hl (children (finCycPrev s))
termination_by k => k

theorem nativeCactusBoundConst_nonneg {lam : ℝ} (hl : 0 < lam) :
    ∀ {k : ℕ} (T : RootedCactus k), 0 ≤ nativeCactusBoundConst hl T
  | 0, .empty => by unfold nativeCactusBoundConst; exact zero_le_one
  | _ + 1, .node V _h0 children => by
      unfold nativeCactusBoundConst
      refine mul_nonneg ((nativeQCumulant_chebRep hl V.card).norm_nonneg (chebR_pos hl).le)
        (Finset.prod_nonneg fun s _ => ?_)
      have _hlt : gapLen V (finCycPrev s) < _ + 1 := gapLen_lt V (finCycPrev s)
      exact nativeCactusBoundConst_nonneg hl (children (finCycPrev s))
termination_by k => k

/-- Measurability and pointwise `L^∞` bound on `(-a_λ, a_λ]` for `nativeCactusCondFn` on ANY
bounded `AEStronglyMeasurable` test functions. -/
theorem nativeCactusCondFn_aesm_and_bound {lam : ℝ} (hl : 0 < lam) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (Bs : Fin k → ℝ),
      (∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ)) →
      (∀ i, 0 ≤ Bs i) →
      (∀ i, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ Bs i) →
      AEStronglyMeasurable (nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs) (qLaw hl : Measure ℝ) ∧
      ∀ x₀ ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam),
        |nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs x₀| ≤
          nativeCactusBoundConst hl T * ∏ i : Fin k, Bs i
  | 0, .empty, fs, _, _, _, _ => by
      refine ⟨?_, fun _ _ => by simp [nativeCactusCondFn, nativeCactusBoundConst]⟩
      have h1 : nativeCactusCondFn hl (nativeQCumulantDensity hl) .empty fs = fun _ => 1 :=
        funext fun _ => by simp [nativeCactusCondFn]
      rw [h1]
      exact aestronglyMeasurable_const
  | k + 1, .node V h0 children, fs, Bs, hfm, hBnn, hBbd => by
      let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
      let IocI := Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)
      let μ : Measure ℝ := qLaw hl
      let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ : Fin (V.card - 1) => μ
      have hch_all : ∀ s : Fin V.card,
          AEStronglyMeasurable
            (nativeCactusCondFn hl (nativeQCumulantDensity hl)
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s))) μ ∧
          ∀ x ∈ IocI,
            |nativeCactusCondFn hl (nativeQCumulantDensity hl)
              (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) x| ≤
              nativeCactusBoundConst hl (children (finCycPrev s)) *
                ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u := by
        intro s
        have _hlt : gapLen V (finCycPrev s) < k + 1 := gapLen_lt V (finCycPrev s)
        exact nativeCactusCondFn_aesm_and_bound hl (children (finCycPrev s))
          (gapSubfun V fs (finCycPrev s)) (gapSubfun V Bs (finCycPrev s))
          (fun u => hfm _) (fun u => hBnn _) (fun u => hBbd _)
      -- Product of `Bs` over outer vertices and all gaps equals `∏ i : Fin (k + 1), Bs i`!
      have hB_prod : (∏ s : Fin V.card, Bs (outerIdx V s) *
            ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) =
          ∏ i : Fin (k + 1), Bs i := by
        let S_outer : Finset (Fin (k + 1)) := Finset.univ.image (outerIdx V)
        have houter_prod : (∏ s : Fin V.card, Bs (outerIdx V s)) = ∏ i ∈ S_outer, Bs i :=
          (Finset.prod_image fun a _ b _ h => (outerIdx_strictMono V).injective h).symm
        let gapIdxFn (s : Fin V.card) (u : Fin (gapLen V (finCycPrev s))) : Fin (k + 1) :=
          ⟨gapStart V (finCycPrev s) + 1 + u.val,
            by have := gapEnd_le V (finCycPrev s); have := u.isLt; unfold gapLen at *; omega⟩
        let S_gap : Fin V.card → Finset (Fin (k + 1)) := fun s =>
          Finset.univ.image (gapIdxFn s)
        have hgap_prod : ∀ s : Fin V.card,
            (∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) =
              ∏ i ∈ S_gap s, Bs i := fun s => by
          unfold gapSubfun
          exact (Finset.prod_image (f := Bs) (g := gapIdxFn s) fun a _ b _ h => by
            apply Fin.ext; have hv := congrArg Fin.val h; dsimp only [gapIdxFn] at hv; omega).symm
        have hdisj_gaps : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin V.card))) S_gap := by
          intro s₁ _ s₂ _ hne
          refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hi1
          obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hi2
          have htne : finCycPrev s₁ ≠ finCycPrev s₂ := fun h => hne (by rw [← finCycNext_finCycPrev s₁, ← finCycNext_finCycPrev s₂, h])
          have hv : gapStart V (finCycPrev s₂) + 1 + u₂.val = gapStart V (finCycPrev s₁) + 1 + u₁.val :=
            congrArg Fin.val heq
          have hu1 := u₁.isLt; have hu2 := u₂.isLt; unfold gapLen at hu1 hu2
          rcases lt_or_gt_of_ne htne with hlt | hgt
          · have hge : gapEnd V (finCycPrev s₁) ≤ gapStart V (finCycPrev s₂) := by
              unfold gapEnd; rw [dif_pos (by have := (finCycPrev s₂).isLt; omega)]
              exact (outerIdx_strictMono V).monotone
                (show (⟨(finCycPrev s₁).val + 1, by have := (finCycPrev s₂).isLt; omega⟩ : Fin V.card) ≤ finCycPrev s₂ from hlt)
            omega
          · have hge : gapEnd V (finCycPrev s₂) ≤ gapStart V (finCycPrev s₁) := by
              unfold gapEnd; rw [dif_pos (by have := (finCycPrev s₁).isLt; omega)]
              exact (outerIdx_strictMono V).monotone
                (show (⟨(finCycPrev s₂).val + 1, by have := (finCycPrev s₁).isLt; omega⟩ : Fin V.card) ≤ finCycPrev s₁ from hgt)
            omega
        have hdisj_og : Disjoint S_outer (Finset.univ.biUnion S_gap) := by
          rw [Finset.disjoint_left]
          intro i hiO hiG
          obtain ⟨s₀, _, rfl⟩ := Finset.mem_image.mp hiO
          obtain ⟨s, _, hiGs⟩ := Finset.mem_biUnion.mp hiG
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hiGs
          have hmemV : outerIdx V s₀ ∈ V := outerIdx_mem V s₀
          have hv : gapStart V (finCycPrev s) + 1 + u.val = (outerIdx V s₀).val := congrArg Fin.val heq
          have hlt1 : gapStart V (finCycPrev s) < (outerIdx V s₀).val := by omega
          have hgt_s : finCycPrev s < s₀ := (outerIdx_strictMono V).lt_iff_lt.mp hlt1
          have hge2 : gapEnd V (finCycPrev s) ≤ (outerIdx V s₀).val := by
            unfold gapEnd; rw [dif_pos (by have := s₀.isLt; omega)]
            exact (outerIdx_strictMono V).monotone
              (show (⟨(finCycPrev s).val + 1, by have := s₀.isLt; omega⟩ : Fin V.card) ≤ s₀ from hgt_s)
          have hu := u.isLt; unfold gapLen at hu; omega
        have hunion : S_outer ∪ Finset.univ.biUnion S_gap = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hiV : i ∈ V
          · left; obtain ⟨s, hs⟩ := exists_outerIdx_of_mem V hiV
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
          · right; obtain ⟨t, ht1, ht2⟩ := exists_gap_of_not_mem V h0 hiV
            refine Finset.mem_biUnion.mpr ⟨finCycNext t, Finset.mem_univ _, ?_⟩
            dsimp only [S_gap]
            refine Finset.mem_image.mpr ⟨⟨i.val - gapStart V t - 1, by
              rw [finCycPrev_finCycNext]; unfold gapLen; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext; dsimp only [gapIdxFn]; rw [finCycPrev_finCycNext]; omega
        rw [Finset.prod_mul_distrib, houter_prod,
          Finset.prod_congr rfl (fun s _ => hgap_prod s),
          ← Finset.prod_biUnion hdisj_gaps,
          ← Finset.prod_union hdisj_og, hunion]
      -- Measurability of the joint integrand on `μ.prod μ'`
      let xsP : ℝ × (Fin (V.card - 1) → ℝ) → Fin V.card → ℝ := fun p s =>
        if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩
      have hxsP_mp : ∀ s : Fin V.card, MeasurePreserving (fun p => xsP p s) (μ.prod μ') μ := by
        intro s
        by_cases hs : s.val = 0
        · have heq : (fun p : ℝ × (Fin (V.card - 1) → ℝ) => xsP p s) = Prod.fst := by
            funext p; simp [xsP, hs]
          rw [heq]; exact MeasureTheory.measurePreserving_fst
        · have heq : (fun p : ℝ × (Fin (V.card - 1) → ℝ) => xsP p s) =
              (fun ys : Fin (V.card - 1) → ℝ => ys ⟨s.val - 1, by omega⟩) ∘ Prod.snd := by
            funext p; simp [xsP, hs]
          rw [heq]
          exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) ⟨s.val - 1, by omega⟩).comp
            MeasureTheory.measurePreserving_snd
      have hxsP_cont : Continuous xsP :=
        continuous_pi fun s => by
          by_cases hs : s.val = 0
          · simp only [xsP, hs, ↓reduceDIte]; exact continuous_fst
          · simp only [xsP, hs, ↓reduceDIte]; exact (continuous_apply _).comp continuous_snd
      have hc_aesm : AEStronglyMeasurable (fun p : ℝ × (Fin (V.card - 1) → ℝ) =>
          nativeQCumulantDensity hl (xsP p)) (μ.prod μ') := by
        let Kprod : Set (ℝ × (Fin (V.card - 1) → ℝ)) := I ×ˢ (Set.pi Set.univ fun _ => I)
        have hKms : MeasurableSet Kprod := measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
        have hco : ContinuousOn (fun p => nativeQCumulantDensity hl (xsP p)) Kprod :=
          (nativeQCumulantDensity_continuousOn hl V.card).comp hxsP_cont.continuousOn fun p hp s _ => by
            dsimp only [xsP]; split_ifs
            · exact hp.1
            · exact hp.2 _ (Set.mem_univ _)
        have haeK : ∀ᵐ p ∂(μ.prod μ'), p ∈ Kprod := by
          have h1 := (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ')).quasiMeasurePreserving.ae (qLaw_ae_mem_Icc hl)
          have h2 := (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ')).quasiMeasurePreserving.ae (ae_pi_mem_Icc hl (V.card - 1))
          exact (h1.and h2).mono fun p hp => ⟨hp.1, hp.2⟩
        exact ((aestronglyMeasurable_indicator_iff hKms).mpr (hco.aestronglyMeasurable hKms)).congr
          (haeK.mono fun p hp => Set.indicator_of_mem hp _)
      have hprod_aesm : AEStronglyMeasurable (fun p : ℝ × (Fin (V.card - 1) → ℝ) =>
          ∏ s : Fin V.card,
            fs (outerIdx V s) (xsP p s) *
              nativeCactusCondFn hl (nativeQCumulantDensity hl)
                (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP p s)) (μ.prod μ') :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ =>
          ((hfm (outerIdx V s)).comp_measurePreserving (hxsP_mp s)).mul
            ((hch_all s).1.comp_measurePreserving (hxsP_mp s))
      have haesm_out : AEStronglyMeasurable (nativeCactusCondFn hl (nativeQCumulantDensity hl)
          (.node V h0 children) fs) μ := by
        have hint_p := (hc_aesm.mul hprod_aesm).integral_prod_right'
        have hfun : nativeCactusCondFn hl (nativeQCumulantDensity hl) (.node V h0 children) fs =
            fun x => ∫ y : Fin (V.card - 1) → ℝ,
              ((fun p => nativeQCumulantDensity hl (xsP p)) * fun p =>
                ∏ s : Fin V.card,
                  fs (outerIdx V s) (xsP p s) *
                    nativeCactusCondFn hl (nativeQCumulantDensity hl)
                      (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP p s)) (x, y) ∂μ' := by
          funext x; rw [nativeCactusCondFn]; rfl
        rw [hfun]
        exact hint_p
      refine ⟨haesm_out, fun x₀ hx₀ => ?_⟩
      unfold nativeCactusCondFn nativeCactusBoundConst
      rw [← hB_prod]
      have hconst_nn : 0 ≤ (nativeQCumulant_chebRep hl V.card).norm *
          (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
          (∏ s : Fin V.card, Bs (outerIdx V s) *
            ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by
        refine mul_nonneg (mul_nonneg ((nativeQCumulant_chebRep hl V.card).norm_nonneg (chebR_pos hl).le)
          (Finset.prod_nonneg fun s _ => ?_))
          (Finset.prod_nonneg fun s _ => mul_nonneg (hBnn _) (Finset.prod_nonneg fun u _ => hBnn _))
        have _hlt : gapLen V (finCycPrev s) < k + 1 := gapLen_lt V (finCycPrev s)
        exact nativeCactusBoundConst_nonneg hl (children (finCycPrev s))
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ ys : Fin (V.card - 1) → ℝ,
            |nativeQCumulantDensity hl (xsP (x₀, ys)) *
              ∏ s : Fin V.card,
                fs (outerIdx V s) (xsP (x₀, ys) s) *
                  nativeCactusCondFn hl (nativeQCumulantDensity hl)
                    (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)| ∂μ'
          ≤ ∫ _ : Fin (V.card - 1) → ℝ,
              ((nativeQCumulant_chebRep hl V.card).norm *
                (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
                (∏ s : Fin V.card, Bs (outerIdx V s) *
                  ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u)) ∂μ' := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · -- Integrability of `|integrand|` at fixed `x₀ ∈ IocI`
              have hxs_m : ∀ s : Fin V.card, AEStronglyMeasurable
                  (fun ys : Fin (V.card - 1) → ℝ =>
                    fs (outerIdx V s) (xsP (x₀, ys) s) *
                      nativeCactusCondFn hl (nativeQCumulantDensity hl)
                        (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)) μ' := by
                intro s
                by_cases hs : s.val = 0
                · have heq : (fun ys : Fin (V.card - 1) → ℝ =>
                      fs (outerIdx V s) (xsP (x₀, ys) s) *
                        nativeCactusCondFn hl (nativeQCumulantDensity hl)
                          (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)) =
                      fun _ => fs (outerIdx V s) x₀ *
                        nativeCactusCondFn hl (nativeQCumulantDensity hl)
                          (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) x₀ := by
                    funext ys; simp [xsP, hs]
                  rw [heq]; exact aestronglyMeasurable_const
                · have hmp : MeasurePreserving (fun ys : Fin (V.card - 1) → ℝ => xsP (x₀, ys) s) μ' μ := by
                    have heq : (fun ys : Fin (V.card - 1) → ℝ => xsP (x₀, ys) s) =
                        fun ys => ys ⟨s.val - 1, by omega⟩ := by funext ys; simp [xsP, hs]
                    rw [heq]
                    exact MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) ⟨s.val - 1, by omega⟩
                  exact ((hfm (outerIdx V s)).comp_measurePreserving hmp).mul
                    ((hch_all s).1.comp_measurePreserving hmp)
              have hc_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                  nativeQCumulantDensity hl (xsP (x₀, ys))) μ' := by
                let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
                have hKms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
                have hco : ContinuousOn (fun ys => nativeQCumulantDensity hl (xsP (x₀, ys))) Kpi :=
                  (nativeQCumulantDensity_continuousOn hl V.card).comp
                    (hxsP_cont.comp (continuous_const.prodMk continuous_id)).continuousOn fun ys hys s _ => by
                      dsimp only [xsP]; split_ifs
                      · exact ⟨hx₀.1.le, hx₀.2⟩
                      · exact hys _ (Set.mem_univ _)
                exact ((aestronglyMeasurable_indicator_iff hKms).mpr (hco.aestronglyMeasurable hKms)).congr
                  ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
              have hint_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
                  |nativeQCumulantDensity hl (xsP (x₀, ys)) *
                    ∏ s : Fin V.card,
                      fs (outerIdx V s) (xsP (x₀, ys) s) *
                        nativeCactusCondFn hl (nativeQCumulantDensity hl)
                          (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)|) μ' :=
                continuous_abs.comp_aestronglyMeasurable
                  (hc_m.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => hxs_m s))
              refine (integrable_const ((nativeQCumulant_chebRep hl V.card).norm *
                (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
                (∏ s : Fin V.card, Bs (outerIdx V s) *
                  ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u))).mono' hint_m ?_
              filter_upwards [ae_pi_mem_Ioc hl (V.card - 1)] with ys hys
              rw [Real.norm_eq_abs, abs_abs, abs_mul, Finset.abs_prod]
              have hxs_Ioc : ∀ s : Fin V.card, xsP (x₀, ys) s ∈ IocI := fun s => by
                dsimp only [xsP]; split_ifs; exact hx₀; exact hys _
              have h1 := nativeQCumulantDensity_abs_le hl (xs := xsP (x₀, ys)) fun s => ⟨(hxs_Ioc s).1.le, (hxs_Ioc s).2⟩
              have h2 : (∏ s : Fin V.card, |fs (outerIdx V s) (xsP (x₀, ys) s) *
                    nativeCactusCondFn hl (nativeQCumulantDensity hl)
                      (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)|) ≤
                  (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
                  (∏ s : Fin V.card, Bs (outerIdx V s) *
                    ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
                rw [abs_mul]
                have hfa := hBbd (outerIdx V s) (xsP (x₀, ys) s) (hxs_Ioc s)
                have hca := (hch_all s).2 (xsP (x₀, ys) s) (hxs_Ioc s)
                calc |fs (outerIdx V s) (xsP (x₀, ys) s)| *
                      |nativeCactusCondFn hl (nativeQCumulantDensity hl)
                        (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)|
                    ≤ Bs (outerIdx V s) * (nativeCactusBoundConst hl (children (finCycPrev s)) *
                        ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) :=
                      mul_le_mul hfa hca (abs_nonneg _) (hBnn _)
                  _ = nativeCactusBoundConst hl (children (finCycPrev s)) *
                        (Bs (outerIdx V s) *
                          ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by ring
              calc |nativeQCumulantDensity hl (xsP (x₀, ys))| * _
                  ≤ (nativeQCumulant_chebRep hl V.card).norm * _ :=
                    mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      ((nativeQCumulant_chebRep hl V.card).norm_nonneg (chebR_pos hl).le)
                _ = _ := by ring
            · filter_upwards [ae_pi_mem_Ioc hl (V.card - 1)] with ys hys
              rw [abs_mul, Finset.abs_prod]
              have hxs_Ioc : ∀ s : Fin V.card, xsP (x₀, ys) s ∈ IocI := fun s => by
                dsimp only [xsP]; split_ifs; exact hx₀; exact hys _
              have h1 := nativeQCumulantDensity_abs_le hl (xs := xsP (x₀, ys)) fun s => ⟨(hxs_Ioc s).1.le, (hxs_Ioc s).2⟩
              have h2 : (∏ s : Fin V.card, |fs (outerIdx V s) (xsP (x₀, ys) s) *
                    nativeCactusCondFn hl (nativeQCumulantDensity hl)
                      (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)|) ≤
                  (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
                  (∏ s : Fin V.card, Bs (outerIdx V s) *
                    ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => ?_
                rw [abs_mul]
                have hfa := hBbd (outerIdx V s) (xsP (x₀, ys) s) (hxs_Ioc s)
                have hca := (hch_all s).2 (xsP (x₀, ys) s) (hxs_Ioc s)
                calc |fs (outerIdx V s) (xsP (x₀, ys) s)| *
                      |nativeCactusCondFn hl (nativeQCumulantDensity hl)
                        (children (finCycPrev s)) (gapSubfun V fs (finCycPrev s)) (xsP (x₀, ys) s)|
                    ≤ Bs (outerIdx V s) * (nativeCactusBoundConst hl (children (finCycPrev s)) *
                        ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) :=
                      mul_le_mul hfa hca (abs_nonneg _) (hBnn _)
                  _ = nativeCactusBoundConst hl (children (finCycPrev s)) *
                        (Bs (outerIdx V s) *
                          ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by ring
              calc |nativeQCumulantDensity hl (xsP (x₀, ys))| * _
                  ≤ (nativeQCumulant_chebRep hl V.card).norm * _ :=
                    mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      ((nativeQCumulant_chebRep hl V.card).norm_nonneg (chebR_pos hl).le)
                _ = _ := by ring
        _ = (nativeQCumulant_chebRep hl V.card).norm *
              (∏ s : Fin V.card, nativeCactusBoundConst hl (children (finCycPrev s))) *
              (∏ s : Fin V.card, Bs (outerIdx V s) *
                ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V Bs (finCycPrev s) u) := by
            simp [μ']
termination_by k => k

theorem nativeCactusVal_abs_le_bounded {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (Bs : Fin k → ℝ)
    (hfm : ∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ))
    (hBnn : ∀ i, 0 ≤ Bs i)
    (hBbd : ∀ i, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ Bs i) :
    |nativeCactusVal hl (nativeQCumulantDensity hl) T fs| ≤
      nativeCactusBoundConst hl T * ∏ i : Fin k, Bs i := by
  let μ : Measure ℝ := qLaw hl
  have h := nativeCactusCondFn_aesm_and_bound hl T fs Bs hfm hBnn hBbd
  have h1 : AEStronglyMeasurable (nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs) μ := h.1
  unfold nativeCactusVal
  calc |∫ x₀, nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs x₀ ∂μ|
      ≤ ∫ x₀, |nativeCactusCondFn hl (nativeQCumulantDensity hl) T fs x₀| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (nativeCactusBoundConst hl T * ∏ i : Fin k, Bs i) ∂μ := by
        refine integral_mono_ae
          ((integrable_const _).mono' (continuous_abs.comp_aestronglyMeasurable h1)
            ((qLaw_ae_mem_Ioc hl).mono fun x₀ hx₀ => by
              rw [Real.norm_eq_abs, abs_abs]; exact h.2 x₀ hx₀))
          (integrable_const _)
          ((qLaw_ae_mem_Ioc hl).mono fun x₀ hx₀ => h.2 x₀ hx₀)
    _ = nativeCactusBoundConst hl T * ∏ i : Fin k, Bs i := by simp [μ]

/-- Single-slot additivity of `nativeCactusCondFn` for arbitrary bounded `AEStronglyMeasurable`
test functions on `(-a_λ, a_λ]`. -/
theorem nativeCactusCondFn_update_add_bounded {lam : ℝ} (hl : 0 < lam) :
    ∀ {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (g₁ g₂ : ℝ → ℝ),
      (∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ)) →
      (∀ i, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ B) →
      AEStronglyMeasurable g₁ (qLaw hl : Measure ℝ) →
      (∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |g₁ x| ≤ B) →
      AEStronglyMeasurable g₂ (qLaw hl : Measure ℝ) →
      (∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |g₂ x| ≤ B) →
      ∀ x₀ ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam),
        nativeCactusCondFn hl (nativeQCumulantDensity hl) T (Function.update fs i₀ (fun x => g₁ x + g₂ x)) x₀ =
          nativeCactusCondFn hl (nativeQCumulantDensity hl) T (Function.update fs i₀ g₁) x₀ +
          nativeCactusCondFn hl (nativeQCumulantDensity hl) T (Function.update fs i₀ g₂) x₀
  | 0, .empty, _, i₀, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 i₀
  | k + 1, .node V h0 children, fs, i₀, g₁, g₂, hfm, hfb, hg1m, hg1b, hg2m, hg2b, x₀, hx₀ => by
      let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
      let IocI := Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)
      let μ : Measure ℝ := qLaw hl
      let μ' : Measure (Fin (V.card - 1) → ℝ) := Measure.pi fun _ : Fin (V.card - 1) => μ
      let f12 := Function.update fs i₀ (fun x => g₁ x + g₂ x)
      let f1 := Function.update fs i₀ g₁
      let f2 := Function.update fs i₀ g₂
      have hint_node : ∀ (f' : Fin (k + 1) → ℝ → ℝ),
          (∀ i, AEStronglyMeasurable (f' i) μ) →
          (∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |f' i x| ≤ B) →
          Integrable (fun ys : Fin (V.card - 1) → ℝ =>
            let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
            nativeQCumulantDensity hl xs * ∏ s : Fin V.card,
              f' (outerIdx V s) (xs s) *
                nativeCactusCondFn hl (nativeQCumulantDensity hl)
                  (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s)) (xs s)) μ' := by
        intro f' hf'm hf'b
        choose B' hB'nn hB'bd using hf'b
        have hch' : ∀ s : Fin V.card,
            AEStronglyMeasurable
              (nativeCactusCondFn hl (nativeQCumulantDensity hl)
                (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s))) μ ∧
            ∀ x ∈ IocI,
              |nativeCactusCondFn hl (nativeQCumulantDensity hl)
                (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s)) x| ≤
                nativeCactusBoundConst hl (children (finCycPrev s)) *
                  ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V B' (finCycPrev s) u := fun s => by
          have _hlt : gapLen V (finCycPrev s) < k + 1 := gapLen_lt V (finCycPrev s)
          exact nativeCactusCondFn_aesm_and_bound hl (children (finCycPrev s))
            (gapSubfun V f' (finCycPrev s)) (gapSubfun V B' (finCycPrev s))
            (fun _ => hf'm _) (fun _ => hB'nn _) (fun _ => hB'bd _)
        have hc_m : AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
            nativeQCumulantDensity hl (fun s : Fin V.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) μ' := by
          let Kpi : Set (Fin (V.card - 1) → ℝ) := Set.pi Set.univ fun _ => I
          have hKms : MeasurableSet Kpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
          have hxs_c : Continuous (fun ys : Fin (V.card - 1) → ℝ =>
              (fun s : Fin V.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) :=
            continuous_pi fun s => by by_cases hs : s.val = 0; simp [hs]; exact continuous_const; simp [hs]; exact continuous_apply _
          have hco : ContinuousOn (fun ys =>
              nativeQCumulantDensity hl (fun s : Fin V.card => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) Kpi :=
            (nativeQCumulantDensity_continuousOn hl V.card).comp hxs_c.continuousOn fun ys hys s _ => by
              dsimp only; split_ifs; exact ⟨hx₀.1.le, hx₀.2⟩; exact hys _ (Set.mem_univ _)
          exact ((aestronglyMeasurable_indicator_iff hKms).mpr (hco.aestronglyMeasurable hKms)).congr
            ((ae_pi_mem_Icc hl (V.card - 1)).mono fun ys hys => Set.indicator_of_mem hys _)
        have hfac_m : ∀ s : Fin V.card, AEStronglyMeasurable (fun ys : Fin (V.card - 1) → ℝ =>
            f' (outerIdx V s) (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) *
              nativeCactusCondFn hl (nativeQCumulantDensity hl)
                (children (finCycPrev s)) (gapSubfun V f' (finCycPrev s))
                (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩)) μ' := by
          intro s
          by_cases hs : s.val = 0
          · simp only [hs, ↓reduceDIte]; exact aestronglyMeasurable_const
          · simp only [hs, ↓reduceDIte]
            have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (V.card - 1) => μ) ⟨s.val - 1, by omega⟩
            exact ((hf'm (outerIdx V s)).comp_measurePreserving hmp).mul ((hch' s).1.comp_measurePreserving hmp)
        refine (integrable_const ((nativeQCumulant_chebRep hl V.card).norm *
            ∏ s : Fin V.card, B' (outerIdx V s) *
              (nativeCactusBoundConst hl (children (finCycPrev s)) *
                ∏ u : Fin (gapLen V (finCycPrev s)), gapSubfun V B' (finCycPrev s) u))).mono'
          (hc_m.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ => hfac_m s)) ?_
        filter_upwards [ae_pi_mem_Ioc hl (V.card - 1)] with ys hys
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hxs_Ioc : ∀ s : Fin V.card, (if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩) ∈ IocI := fun s => by
          split_ifs; exact hx₀; exact hys _
        refine mul_le_mul (nativeQCumulantDensity_abs_le hl fun s => ⟨(hxs_Ioc s).1.le, (hxs_Ioc s).2⟩)
          (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => by
            rw [abs_mul]
            exact mul_le_mul (hB'bd (outerIdx V s) _ (hxs_Ioc s)) ((hch' s).2 _ (hxs_Ioc s)) (abs_nonneg _) (hB'nn _))
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((nativeQCumulant_chebRep hl V.card).norm_nonneg (chebR_pos hl).le)
      have hf1m : ∀ i, AEStronglyMeasurable (f1 i) μ := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [f1, Function.update_self]; exact hg1m
        · simp only [f1, Function.update_of_ne h]; exact hfm i
      have hf1b : ∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |f1 i x| ≤ B := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [f1, Function.update_self]; exact hg1b
        · simp only [f1, Function.update_of_ne h]; exact hfb i
      have hf2m : ∀ i, AEStronglyMeasurable (f2 i) μ := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [f2, Function.update_self]; exact hg2m
        · simp only [f2, Function.update_of_ne h]; exact hfm i
      have hf2b : ∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |f2 i x| ≤ B := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [f2, Function.update_self]; exact hg2b
        · simp only [f2, Function.update_of_ne h]; exact hfb i
      rw [nativeCactusCondFn, nativeCactusCondFn, nativeCactusCondFn,
        ← integral_add (hint_node f1 hf1m hf1b) (hint_node f2 hf2m hf2b)]
      refine integral_congr_ae ?_
      filter_upwards [ae_pi_mem_Ioc hl (V.card - 1)] with ys hys
      let xs : Fin V.card → ℝ := fun s => if hs : s.val = 0 then x₀ else ys ⟨s.val - 1, by omega⟩
      have hxs_Ioc : ∀ s : Fin V.card, xs s ∈ IocI := fun s => by dsimp only [xs]; split_ifs; exact hx₀; exact hys _
      by_cases hiV : i₀ ∈ V
      · obtain ⟨s₀, hs₀⟩ := exists_outerIdx_of_mem V hiV
        have hgap_eq : ∀ (f' : Fin (k + 1) → ℝ → ℝ), (∀ j, j ≠ i₀ → f' j = fs j) →
            ∀ t : Fin V.card, gapSubfun V f' t = gapSubfun V fs t := by
          intro f' hne t; funext u
          have hne_idx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro hEq
            have hu_notV : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ∉ V := by
              intro hmem; obtain ⟨s', hs'⟩ := exists_outerIdx_of_mem V hmem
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
        have hfac_eq : ∀ s : Fin V.card, s ≠ s₀ →
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
            f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) ∧
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
            f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) := by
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
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          ∏ s ∈ Finset.univ.erase s₀,
            f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) :=
          Finset.prod_congr rfl fun s hs => (hfac_eq s (Finset.mem_erase.mp hs).1).1
        have hrest2 : (∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          ∏ s ∈ Finset.univ.erase s₀,
            f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) :=
          Finset.prod_congr rfl fun s hs => (hfac_eq s (Finset.mem_erase.mp hs).1).2
        rw [← hrest1, ← hrest2]
        have h012 : f12 (outerIdx V s₀) (xs s₀) = g₁ (xs s₀) + g₂ (xs s₀) := by rw [hs₀]; simp [f12]
        have h01 : f1 (outerIdx V s₀) (xs s₀) = g₁ (xs s₀) := by rw [hs₀]; simp [f1]
        have h02 : f2 (outerIdx V s₀) (xs s₀) = g₂ (xs s₀) := by rw [hs₀]; simp [f2]
        change nativeQCumulantDensity hl xs * (f12 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          nativeQCumulantDensity hl xs * (f1 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) +
          nativeQCumulantDensity hl xs * (f2 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s))
        rw [h012, h01, h02,
          hgap_eq f12 (fun _ h => Function.update_of_ne h _ _),
          hgap_eq f1 (fun _ h => Function.update_of_ne h _ _),
          hgap_eq f2 (fun _ h => Function.update_of_ne h _ _)]
        ring
      · obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_gap_of_not_mem V h0 hiV
        let s₀ : Fin V.card := finCycNext t₀
        have hprev_s₀ : finCycPrev s₀ = t₀ := finCycPrev_finCycNext t₀
        let u₀ : Fin (gapLen V t₀) := ⟨i₀.val - gapStart V t₀ - 1, by unfold gapLen; omega⟩
        have houter_ne : ∀ s : Fin V.card, outerIdx V s ≠ i₀ := fun s h => hiV (h ▸ outerIdx_mem V s)
        have hgap_t₀ : ∀ (g' : ℝ → ℝ),
            gapSubfun V (Function.update fs i₀ g') t₀ = Function.update (gapSubfun V fs t₀) u₀ g' := by
          intro g'; funext u
          by_cases hu : u = u₀
          · subst hu; unfold gapSubfun
            rw [show (⟨gapStart V t₀ + 1 + u₀.val, by have := gapEnd_le V t₀; have := u₀.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) = i₀ from
                Fin.ext (by dsimp only [u₀]; omega),
              Function.update_self, Function.update_self]
          · have hidx : (⟨gapStart V t₀ + 1 + u.val, by have := gapEnd_le V t₀; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
              intro hEq; apply hu; apply Fin.ext
              have hval : gapStart V t₀ + 1 + u.val = i₀.val := congrArg Fin.val hEq
              change u.val = i₀.val - gapStart V t₀ - 1; omega
            unfold gapSubfun; rw [Function.update_of_ne hidx, Function.update_of_ne hu]
        have hgap_other : ∀ (g' : ℝ → ℝ) (t : Fin V.card), t ≠ t₀ →
            gapSubfun V (Function.update fs i₀ g') t = gapSubfun V fs t := by
          intro g' t ht; funext u
          have hidx : (⟨gapStart V t + 1 + u.val, by have := gapEnd_le V t; have := u.isLt; unfold gapLen at *; omega⟩ : Fin (k + 1)) ≠ i₀ := by
            intro hEq
            have hv : gapStart V t + 1 + u.val = i₀.val := congrArg Fin.val hEq
            have hu_lt : u.val < gapLen V t := u.isLt
            rcases lt_or_gt_of_ne ht with hlt | hgt
            · have hge : gapEnd V t ≤ gapStart V t₀ := by
                unfold gapEnd; rw [dif_pos (by have := t₀.isLt; omega)]
                exact (outerIdx_strictMono V).monotone (show (⟨t.val + 1, by have := t₀.isLt; omega⟩ : Fin V.card) ≤ t₀ from hlt)
              unfold gapLen at hu_lt; omega
            · have hge : gapEnd V t₀ ≤ gapStart V t := by
                unfold gapEnd; rw [dif_pos (by have := t.isLt; omega)]
                exact (outerIdx_strictMono V).monotone (show (⟨t₀.val + 1, by have := t.isLt; omega⟩ : Fin V.card) ≤ t from hgt)
              unfold gapLen at hu_lt; omega
          simp only [gapSubfun, Function.update_of_ne hidx]
        have hfac_other : ∀ s : Fin V.card, s ≠ s₀ →
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
            f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) ∧
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s) =
            f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) := by
          intro s hs
          have hprev_ne : finCycPrev s ≠ t₀ := fun h => hs (by rw [← finCycNext_finCycPrev s, h])
          simp only [f12, f1, f2, Function.update_of_ne (houter_ne s), hgap_other _ _ hprev_ne, and_self]
        dsimp only
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        have hrest1 : (∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          ∏ s ∈ Finset.univ.erase s₀,
            f1 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f1 (finCycPrev s)) (xs s) :=
          Finset.prod_congr rfl fun s hs => (hfac_other s (Finset.mem_erase.mp hs).1).1
        have hrest2 : (∏ s ∈ Finset.univ.erase s₀,
            f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          ∏ s ∈ Finset.univ.erase s₀,
            f2 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f2 (finCycPrev s)) (xs s) :=
          Finset.prod_congr rfl fun s hs => (hfac_other s (Finset.mem_erase.mp hs).1).2
        rw [← hrest1, ← hrest2]
        have hih : nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) =
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) +
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) := by
          have _hlt : gapLen V t₀ < k + 1 := gapLen_lt V t₀
          rw [hprev_s₀, hgap_t₀, hgap_t₀, hgap_t₀]
          exact nativeCactusCondFn_update_add_bounded hl (children t₀) (gapSubfun V fs t₀) u₀ g₁ g₂
            (fun _ => hfm _) (fun _ => hfb _) hg1m hg1b hg2m hg2b (xs s₀) (hxs_Ioc s₀)
        have hfs0 : f12 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) ∧
            f1 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) ∧
            f2 (outerIdx V s₀) (xs s₀) = fs (outerIdx V s₀) (xs s₀) := by
          simp [f12, f1, f2, Function.update_of_ne (houter_ne s₀)]
        change nativeQCumulantDensity hl xs * (f12 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f12 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) =
          nativeQCumulantDensity hl xs * (f1 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f1 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s)) +
          nativeQCumulantDensity hl xs * (f2 (outerIdx V s₀) (xs s₀) *
            nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s₀)) (gapSubfun V f2 (finCycPrev s₀)) (xs s₀) *
            ∏ s ∈ Finset.univ.erase s₀,
              f12 (outerIdx V s) (xs s) * nativeCactusCondFn hl (nativeQCumulantDensity hl) (children (finCycPrev s)) (gapSubfun V f12 (finCycPrev s)) (xs s))
        rw [hfs0.1, hfs0.2.1, hfs0.2.2, hih]; ring
termination_by k => k

theorem nativeCactusVal_update_add_bounded {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k) (g₁ g₂ : ℝ → ℝ)
    (hfm : ∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ))
    (hfb : ∀ i, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ B)
    (hg1m : AEStronglyMeasurable g₁ (qLaw hl : Measure ℝ))
    (hg1b : ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |g₁ x| ≤ B)
    (hg2m : AEStronglyMeasurable g₂ (qLaw hl : Measure ℝ))
    (hg2b : ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |g₂ x| ≤ B) :
    nativeCactusVal hl (nativeQCumulantDensity hl) T (Function.update fs i₀ (fun x => g₁ x + g₂ x)) =
      nativeCactusVal hl (nativeQCumulantDensity hl) T (Function.update fs i₀ g₁) +
      nativeCactusVal hl (nativeQCumulantDensity hl) T (Function.update fs i₀ g₂) := by
  let μ : Measure ℝ := qLaw hl
  let IocI := Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)
  choose Bf hBfnn hBfbd using hfb
  obtain ⟨B1, hB1nn, hB1bd⟩ := hg1b
  obtain ⟨B2, hB2nn, hB2bd⟩ := hg2b
  have hint_upd : ∀ (g : ℝ → ℝ) (B : ℝ), AEStronglyMeasurable g μ → 0 ≤ B → (∀ x ∈ IocI, |g x| ≤ B) →
      Integrable (nativeCactusCondFn hl (nativeQCumulantDensity hl) T (Function.update fs i₀ g)) μ := by
    intro g B hgm hBnn hBbd
    have h := nativeCactusCondFn_aesm_and_bound hl T (Function.update fs i₀ g) (Function.update Bf i₀ B)
      (fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact hgm
        · simp only [Function.update_of_ne hi]; exact hfm i)
      (fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact hBnn
        · simp only [Function.update_of_ne hi]; exact hBfnn i)
      (fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact hBbd
        · simp only [Function.update_of_ne hi]; exact hBfbd i)
    exact (integrable_const _).mono' h.1 ((qLaw_ae_mem_Ioc hl).mono fun x₀ hx₀ => by
      rw [Real.norm_eq_abs]; exact h.2 x₀ hx₀)
  unfold nativeCactusVal
  rw [← integral_add (hint_upd g₁ B1 hg1m hB1nn hB1bd) (hint_upd g₂ B2 hg2m hB2nn hB2bd)]
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Ioc hl] with x₀ hx₀
  exact nativeCactusCondFn_update_add_bounded hl T fs i₀ g₁ g₂ hfm
    (fun i => ⟨Bf i, hBfnn i, hBfbd i⟩) hg1m ⟨B1, hB1nn, hB1bd⟩ hg2m ⟨B2, hB2nn, hB2bd⟩ x₀ hx₀

theorem nativeCactusVal_update_finset_sum_bounded {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs : Fin k → ℝ → ℝ) (i₀ : Fin k)
    {ι : Type*} (S : Finset ι) (wt : ι → ℝ) (us : ι → ℝ → ℝ)
    (hfm : ∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ))
    (hfb : ∀ i, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ B)
    (hum : ∀ α ∈ S, AEStronglyMeasurable (us α) (qLaw hl : Measure ℝ))
    (hub : ∀ α ∈ S, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |us α x| ≤ B) :
    nativeCactusVal hl (nativeQCumulantDensity hl) T
        (Function.update fs i₀ (fun x => ∑ α ∈ S, wt α * us α x)) =
      ∑ α ∈ S, wt α * nativeCactusVal hl (nativeQCumulantDensity hl) T (Function.update fs i₀ (us α)) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : ℝ => (0 : ℝ)) = fun x => (0 : ℝ) * (fun _ => (0 : ℝ)) x := by funext _; ring
      rw [h0, nativeCactusVal_update_smul, zero_mul]
  | insert a s ha ih =>
      have hum_a := hum a (Finset.mem_insert_self a s)
      have hub_a := hub a (Finset.mem_insert_self a s)
      have hum_s : ∀ β ∈ s, AEStronglyMeasurable (us β) (qLaw hl : Measure ℝ) :=
        fun β hβ => hum β (Finset.mem_insert_of_mem hβ)
      have hub_s : ∀ β ∈ s, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |us β x| ≤ B :=
        fun β hβ => hub β (Finset.mem_insert_of_mem hβ)
      have hsum_eq : (fun x => ∑ α ∈ insert a s, wt α * us α x) =
          fun x => wt a * us a x + ∑ α ∈ s, wt α * us α x := by
        funext x; exact Finset.sum_insert ha
      rw [hsum_eq, Finset.sum_insert ha]
      have ha_m : AEStronglyMeasurable (fun x => wt a * us a x) (qLaw hl : Measure ℝ) :=
        hum_a.const_mul (wt a)
      obtain ⟨Ba, hBann, hBabd⟩ := hub_a
      have ha_b : ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |wt a * us a x| ≤ B :=
        ⟨|wt a| * Ba, mul_nonneg (abs_nonneg _) hBann, fun x hx => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBabd x hx) (abs_nonneg _)⟩
      have hs_m : AEStronglyMeasurable (fun x => ∑ α ∈ s, wt α * us α x) (qLaw hl : Measure ℝ) :=
        Finset.aestronglyMeasurable_fun_sum s fun β hβ => (hum_s β hβ).const_mul (wt β)
      have hs_b : ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |∑ α ∈ s, wt α * us α x| ≤ B := by
        have hex : ∀ β : ι, ∃ B ≥ 0, β ∈ s → ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |us β x| ≤ B := by
          intro β; by_cases hβ : β ∈ s
          · obtain ⟨B, hB, hbd⟩ := hub_s β hβ; exact ⟨B, hB, fun _ => hbd⟩
          · exact ⟨0, le_rfl, fun h => absurd h hβ⟩
        choose Bs hBsnn hBsbd using hex
        refine ⟨∑ β ∈ s, |wt β| * Bs β, Finset.sum_nonneg fun β _ => mul_nonneg (abs_nonneg _) (hBsnn β), fun x hx => ?_⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBsbd β hβ x hx) (abs_nonneg _)
      rw [nativeCactusVal_update_add_bounded hl T fs i₀ _ _ hfm hfb ha_m ha_b hs_m hs_b,
        nativeCactusVal_update_smul, ih hum_s hub_s]

/-- Full multilinearity of `nativeCactusVal` over finite linear combinations in all `k` slots. -/
theorem nativeCactusVal_finset_sum_linear {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ}
    {k : ℕ} (T : RootedCactus k) (wt : Fin k → Fin J₀ → ℝ) (u : Fin k → Fin J₀ → ℝ → ℝ)
    (hum : ∀ i α, AEStronglyMeasurable (u i α) (qLaw hl : Measure ℝ))
    (hub : ∀ i α, ∃ B ≥ 0, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |u i α x| ≤ B) :
    nativeCactusVal hl (nativeQCumulantDensity hl) T
        (fun i x => ∑ α : Fin J₀, wt i α * u i α x) =
      ∑ αs : Fin k → Fin J₀, (∏ i : Fin k, wt i (αs i)) *
        nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => u i (αs i) x) := by
  let IocI := Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)
  let g : Fin k → ℝ → ℝ := fun i x => ∑ α : Fin J₀, wt i α * u i α x
  have hgm : ∀ i, AEStronglyMeasurable (g i) (qLaw hl : Measure ℝ) := fun i =>
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ => (hum i α).const_mul (wt i α)
  have hgb : ∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |g i x| ≤ B := by
    intro i
    choose B hBnn hBbd using hub i
    refine ⟨∑ α : Fin J₀, |wt i α| * B α, Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (hBnn α), fun x hx => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBbd α x hx) (abs_nonneg _)
  -- Induct on the prefix length `m ≤ k` of expanded coordinates!
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      nativeCactusVal hl (nativeQCumulantDensity hl) T g =
        ∑ βs : Fin m → Fin J₀, (∏ r : Fin m, wt ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (βs r)) *
          nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x =>
            if hi : i.val < m then u i (βs ⟨i.val, hi⟩) x else g i x) := by
    intro m hm
    induction m with
    | zero =>
        simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, one_mul,
          Nat.not_lt_zero, ↓reduceDIte]
    | succ m ih =>
        rw [ih (Nat.le_of_succ_le hm)]
        let i₀ : Fin k := ⟨m, hm⟩
        have hstep : ∀ βs : Fin m → Fin J₀,
            nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x =>
                if hi : i.val < m then u i (βs ⟨i.val, hi⟩) x else g i x) =
              ∑ α : Fin J₀, wt i₀ α *
                nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x =>
                  if hi : i.val < m + 1 then
                    u i (if hlt : i.val < m then βs ⟨i.val, hlt⟩ else α) x
                  else g i x) := by
          intro βs
          let base : Fin k → ℝ → ℝ := fun i x =>
            if hi : i.val < m then u i (βs ⟨i.val, hi⟩) x else g i x
          have hbase_m : ∀ i, AEStronglyMeasurable (base i) (qLaw hl : Measure ℝ) := fun i => by
            dsimp only [base]; split_ifs; exact hum i _; exact hgm i
          have hbase_b : ∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |base i x| ≤ B := fun i => by
            dsimp only [base]; split_ifs; exact hub i _; exact hgb i
          have hbase_eq : base = Function.update base i₀ (fun x => ∑ α : Fin J₀, wt i₀ α * u i₀ α x) := by
            funext i x; by_cases hi : i = i₀
            · subst hi; simp [base, i₀, g]
            · simp [hi]
          change nativeCactusVal hl (nativeQCumulantDensity hl) T base = _
          conv_lhs => rw [hbase_eq]
          rw [nativeCactusVal_update_finset_sum_bounded hl T base i₀ Finset.univ (wt i₀) (u i₀)
            hbase_m hbase_b (fun α _ => hum i₀ α) (fun α _ => hub i₀ α)]
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 2; funext i x
          by_cases hi : i = i₀
          · subst hi; simp [i₀]
          · rw [Function.update_of_ne hi]
            have hne : i.val ≠ m := fun h => hi (Fin.ext h)
            by_cases hlt : i.val < m
            · have hlt1 : i.val < m + 1 := Nat.lt_succ_of_lt hlt
              simp [base, hlt, hlt1]
            · have hlt1 : ¬ i.val < m + 1 := by omega
              simp [base, hlt, hlt1]
        simp_rw [hstep, Finset.mul_sum]
        -- Reindex `∑ βs, ∑ α` to `∑ γs : Fin (m + 1) → Fin J₀` via `Fin.snoc`!
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun (p : (Fin m → Fin J₀) × Fin J₀) _ => Fin.snoc (α := fun _ => Fin J₀) p.1 p.2)
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ h => by
            refine Prod.ext (funext fun r => ?_) ?_
            · have := congrFun h r.castSucc; simpa [Fin.snoc_castSucc] using this
            · have := congrFun h (Fin.last m); simpa [Fin.snoc_last] using this)
          (fun γs _ => ⟨(Fin.init γs, γs (Fin.last m)), Finset.mem_univ _, Fin.snoc_init_self γs⟩)
          (fun p _ => ?_)
        dsimp only
        rw [Fin.prod_univ_castSucc]
        have hprod_eq : (∏ r : Fin m, wt ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩ (p.1 r)) * wt i₀ p.2 =
            (∏ r : Fin m, wt ⟨r.castSucc.val, lt_of_lt_of_le r.castSucc.isLt hm⟩
              (Fin.snoc (α := fun _ => Fin J₀) p.1 p.2 r.castSucc)) *
              wt ⟨(Fin.last m).val, lt_of_lt_of_le (Fin.last m).isLt hm⟩
                (Fin.snoc (α := fun _ => Fin J₀) p.1 p.2 (Fin.last m)) := by
          simp [Fin.snoc_castSucc, Fin.snoc_last, i₀]
        rw [← mul_assoc, hprod_eq]
        refine congrArg (_ * ·) (congrArg (nativeCactusVal hl (nativeQCumulantDensity hl) T)
          (funext fun i => funext fun x => ?_))
        by_cases hi : i.val < m + 1
        · simp only [hi, ↓reduceDIte]
          by_cases hlt : i.val < m
          · simp only [hlt, ↓reduceDIte]
            have hcast : (⟨i.val, hi⟩ : Fin (m + 1)) = (⟨i.val, hlt⟩ : Fin m).castSucc := rfl
            rw [hcast, Fin.snoc_castSucc]
          · simp only [hlt, ↓reduceDIte]
            have hlast : (⟨i.val, hi⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
            rw [hlast, Fin.snoc_last]
        · simp only [hi, ↓reduceDIte]
  have hfull := hprefix k le_rfl
  rw [hfull]
  refine Finset.sum_congr rfl fun αs _ => ?_
  congr 1; congr 1; funext i x; simp [i.isLt]

/-- Multilinear `L^∞` stability of `nativeCactusVal` on bounded `AEStronglyMeasurable` test functions. -/
theorem nativeCactusVal_sub_le_bounded {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (T : RootedCactus k) (fs gs : Fin k → ℝ → ℝ) (Bs δs : Fin k → ℝ)
    (hfm : ∀ i, AEStronglyMeasurable (fs i) (qLaw hl : Measure ℝ))
    (hgm : ∀ i, AEStronglyMeasurable (gs i) (qLaw hl : Measure ℝ))
    (hBnn : ∀ i, 0 ≤ Bs i) (hδnn : ∀ i, 0 ≤ δs i)
    (hBf : ∀ i, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x| ≤ Bs i)
    (hBg : ∀ i, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |gs i x| ≤ Bs i)
    (hδ : ∀ i, ∀ x ∈ Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam), |fs i x - gs i x| ≤ δs i) :
    |nativeCactusVal hl (nativeQCumulantDensity hl) T fs -
      nativeCactusVal hl (nativeQCumulantDensity hl) T gs| ≤
      nativeCactusBoundConst hl T *
        ∑ i : Fin k, δs i * ∏ j ∈ Finset.univ.erase i, Bs j := by
  let IocI := Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam)
  let hyb : ℕ → Fin k → ℝ → ℝ := fun m i x => if i.val < m then gs i x else fs i x
  have hhyb0 : hyb 0 = fs := by funext i x; simp [hyb]
  have hhybk : hyb k = gs := by funext i x; simp [hyb, i.isLt]
  have htel : nativeCactusVal hl (nativeQCumulantDensity hl) T fs -
      nativeCactusVal hl (nativeQCumulantDensity hl) T gs =
      ∑ r : Fin k, (nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb r.val) -
        nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb (r.val + 1))) := by
    rw [← hhyb0, ← hhybk, Fin.sum_univ_eq_sum_range (fun m =>
      nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb m) -
        nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb (m + 1)))]
    exact (Finset.sum_range_sub' (fun m => nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb m)) k).symm
  rw [htel, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have hhyb_m : ∀ i, AEStronglyMeasurable (hyb r.val i) (qLaw hl : Measure ℝ) := fun i => by
    dsimp only [hyb]; split_ifs; exact hgm i; exact hfm i
  have hhyb_b : ∀ i, ∃ B ≥ 0, ∀ x ∈ IocI, |hyb r.val i x| ≤ B := fun i =>
    ⟨Bs i, hBnn i, fun x hx => by dsimp only [hyb]; split_ifs; exact hBg i x hx; exact hBf i x hx⟩
  have hrew0 : hyb r.val = Function.update (hyb r.val) r (fun x => (fs r x - gs r x) + gs r x) := by
    funext i x; by_cases hi : i = r
    · subst hi; simp [hyb]
    · simp [hi]
  have hrew1 : hyb (r.val + 1) = Function.update (hyb r.val) r (gs r) := by
    funext i x; by_cases hi : i = r
    · subst hi; simp [hyb]
    · rw [Function.update_of_ne hi]; dsimp only [hyb]
      have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
      have hiff : i.val < r.val + 1 ↔ i.val < r.val := by omega
      simp [hiff]
  have hdiff_eq : nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb r.val) -
      nativeCactusVal hl (nativeQCumulantDensity hl) T (hyb (r.val + 1)) =
      nativeCactusVal hl (nativeQCumulantDensity hl) T (Function.update (hyb r.val) r (fun x => fs r x - gs r x)) := by
    conv_lhs => arg 1; rw [hrew0]
    conv_lhs => arg 2; rw [hrew1]
    rw [nativeCactusVal_update_add_bounded hl T (hyb r.val) r (fun x => fs r x - gs r x) (gs r) hhyb_m hhyb_b
      ((hfm r).sub (hgm r)) ⟨δs r, hδnn r, hδ r⟩ (hgm r) ⟨Bs r, hBnn r, hBg r⟩]
    ring
  rw [hdiff_eq]
  have hbd := nativeCactusVal_abs_le_bounded hl T (Function.update (hyb r.val) r (fun x => fs r x - gs r x))
    (Function.update Bs r (δs r))
    (fun i => by
      by_cases hi : i = r
      · subst hi; simp only [Function.update_self]; exact (hfm i).sub (hgm i)
      · simp only [Function.update_of_ne hi]; exact hhyb_m i)
    (fun i => by
      by_cases hi : i = r
      · subst hi; simp only [Function.update_self]; exact hδnn i
      · simp only [Function.update_of_ne hi]; exact hBnn i)
    (fun i x hx => by
      by_cases hi : i = r
      · subst hi; simp only [Function.update_self]; exact hδ i x hx
      · simp only [Function.update_of_ne hi]; dsimp only [hyb]; split_ifs; exact hBg i x hx; exact hBf i x hx)
  refine hbd.trans_eq ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

/-- Individual native rooted cactus functional evaluated on the `q`-Hermite tensor basis `ns`. -/
def nativeCactusOnBasis {lam : ℝ} (hl : 0 < lam) {k : ℕ} (T : RootedCactus k) (ns : Fin k → ℕ) : ℂ :=
  (nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => orthoQHermite lam (ns i) x) : ℂ)

/-- Individual coarse rooted cactus functional evaluated on the `q`-Hermite tensor basis `ns`. -/
def coarseCactusOnBasis {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (T : RootedCactus k) (ns : Fin k → ℕ) : ℂ :=
  ((J₀ : ℂ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
    (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
      cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs

/-- Cell-averaged native rooted cactus functional evaluated on the `q`-Hermite tensor basis `ns`. -/
def nativeCactusCellOnBasis {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (T : RootedCactus k) (ns : Fin k → ℕ) : ℂ :=
  ((J₀ : ℂ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
    (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
      nativeCactusCellArray hl hJ₀ T αs

/-- Exact decomposition: summing `coarseCactusOnBasis` over all `T : RootedCactus k` recovers
`coarseWordOnBasis hl hJ₀ k ns`. -/
theorem sum_coarseCactusOnBasis_eq_coarseWordOnBasis {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : 0 < k) (ns : Fin k → ℕ) :
    (∑ T : RootedCactus k, coarseCactusOnBasis hl hJ₀ T ns) =
      coarseWordOnBasis hl hJ₀ k ns := by
  unfold coarseCactusOnBasis coarseWordOnBasis
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hJ₀ne : ((J₀ : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hJ₀.ne')
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun αs _ => ?_
  rw [← Finset.mul_sum, sum_cactusArrayVal_eq_normMomentArray J₀ (nativeCoarseMoment hl hJ₀) k hk αs]
  unfold normMomentArray
  have h1 : ((J₀ : ℂ) ^ k)⁻¹ * ((∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
      ((J₀ : ℂ) ^ k * nativeCoarseMoment hl hJ₀ (List.ofFn αs))) =
      ((J₀ : ℂ) ^ k)⁻¹ * (J₀ : ℂ) ^ k * ((∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
        nativeCoarseMoment hl hJ₀ (List.ofFn αs)) := by ring
  rw [h1, inv_mul_cancel₀ hJ₀ne, one_mul]

/-- Exact decomposition: summing `nativeCactusOnBasis` over all `T : RootedCactus k` recovers
`nativeWordOnBasis hl k ns`. -/
theorem sum_nativeCactusOnBasis_eq_nativeWordOnBasis {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (ns : Fin k → ℕ) :
    (∑ T : RootedCactus k, nativeCactusOnBasis hl T ns) =
      nativeWordOnBasis hl k ns := by
  unfold nativeWordOnBasis nativeCactusOnBasis
  rw [nativeContinuousWordMean_eq_sum_cactus hl (fun i => qHermiteBasis hl (ns i)), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  unfold nativeCactusVal
  refine integral_congr_ae ?_
  filter_upwards [qLaw_ae_mem_Icc hl] with x₀ hx₀
  have hcongr : ∀ {m : ℕ} (T' : RootedCactus m) (f₁ f₂ : Fin m → ℝ → ℝ),
      (∀ i, ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), f₁ i x = f₂ i x) →
      ∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        nativeCactusCondFn hl (nativeQCumulantDensity hl) T' f₁ x =
          nativeCactusCondFn hl (nativeQCumulantDensity hl) T' f₂ x := by
    intro m T'
    induction T' with
    | empty => intros; simp [nativeCactusCondFn]
    | node V h0 children ih =>
        intro f₁ f₂ heq x hx
        unfold nativeCactusCondFn
        refine integral_congr_ae ?_
        filter_upwards [ae_pi_mem_Icc hl (V.card - 1)] with ys hys
        dsimp only; congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        have hxsI : (if hs : s.val = 0 then x else ys ⟨s.val - 1, by omega⟩) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
          split_ifs; exact hx; exact hys _ (Set.mem_univ _)
        rw [heq (outerIdx V s) _ hxsI]
        congr 1
        exact ih (finCycPrev s) (gapSubfun V f₁ (finCycPrev s)) (gapSubfun V f₂ (finCycPrev s))
          (fun u y hy => heq _ y hy) _ hxsI
  exact hcongr T (fun i x => orthoQHermite lam (ns i) x)
    (fun i x => singleTestExt hl (qHermiteBasis hl (ns i)) x)
    (fun i x hx => (singleTestExt_qHermiteBasis_eq hl (ns i) hx).symm) x₀ hx₀

/-- Exact identification: `nativeCactusCellOnBasis` equals `nativeCactusVal` evaluated on
the piecewise-constant cell averages `coarseStepAvg (qHermiteBasis (ns i))`. -/
theorem nativeCactusCellOnBasis_eq_val_stepAvg {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (T : RootedCactus k) (ns : Fin k → ℕ) :
    nativeCactusCellOnBasis hl hJ₀ T ns =
      (nativeCactusVal hl (nativeQCumulantDensity hl) T
        (fun i x => coarseStepAvg hl hJ₀ (qHermiteBasis hl (ns i)) x) : ℂ) := by
  unfold nativeCactusCellOnBasis nativeCactusCellArray
  have hJ₀ne : ((J₀ : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hJ₀.ne')
  have hcancel : ((J₀ : ℂ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
      (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
        ((J₀ : ℝ) ^ k * nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℂ) =
      ((∑ αs : Fin k → Fin J₀,
        (∏ i : Fin k, coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i)) *
          nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun αs _ => ?_
    push_cast
    have hrew : ((J₀ : ℂ) ^ k)⁻¹ * ((∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
        ((J₀ : ℂ) ^ k * (nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℂ))) =
        ((J₀ : ℂ) ^ k)⁻¹ * (J₀ : ℂ) ^ k * ((∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
          (nativeCactusVal hl (nativeQCumulantDensity hl) T (fun i x => coarseCellInd hl hJ₀ (αs i) x) : ℂ)) := by ring
    rw [hrew, inv_mul_cancel₀ hJ₀ne, one_mul]
  rw [hcancel]
  congr 1
  symm
  exact nativeCactusVal_finset_sum_linear hl T
    (fun i α => coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) α)
    (fun _ α x => coarseCellInd hl hJ₀ α x)
    (fun _ α => (coarseCellInd_measurable hl hJ₀ α).aestronglyMeasurable)
    (fun _ α => ⟨1, zero_le_one, fun x _ => by
      rw [abs_of_nonneg (coarseCellInd_bounds hl hJ₀ α x).1]
      exact (coarseCellInd_bounds hl hJ₀ α x).2⟩)

/-- Average `L¹` norm of any `k`-array is bounded by `supSliceL1`. -/
theorem avg_L1_le_supSliceL1 {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ} (_hk : 0 < k)
    (A : (Fin k → Fin J₀) → ℂ) :
    ((J₀ : ℝ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀, ‖A αs‖ ≤ supSliceL1 hJ₀ A := by
  rw [← inv_pow]
  exact weightedL1_le_supSliceL1 hJ₀ A

/-- Pointwise basis-mode bound for EVERY individual rooted cactus `T : RootedCactus k` (`0 < k`):
`‖coarseCactusOnBasis T ns - nativeCactusOnBasis T ns‖ ≤ C_T * (∏ i, (ns i + 1)^3) * d₀`. -/
theorem coarseCactusOnBasis_sub_nativeCactusOnBasis_le {lam : ℝ} (hl : 0 < lam)
    {k : ℕ} (hk : 0 < k) (T : RootedCactus k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (ns : Fin k → ℕ),
      ‖coarseCactusOnBasis hl hJ₀ T ns - nativeCactusOnBasis hl T ns‖ ≤
        C * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
  obtain ⟨C_arr, hC_arr_nn, hC_arr⟩ := cactusArrayVal_sub_nativeCactusCellArray_supSliceL1_le hl hk T
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let C_H : ℝ := (a * canonicalHeatPochhammer lam ^ 3)⁻¹
  have hCH_nn : 0 ≤ C_H := by positivity
  let C_tot : ℝ := C_arr * (2 * a) * (qHermiteConst lam) ^ k +
    nativeCactusBoundConst hl T * (k : ℝ) * C_H * (qHermiteConst lam) ^ (k - 1)
  have hC_tot_nn : 0 ≤ C_tot := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (nativeCactusBoundConst_nonneg hl T) (Nat.cast_nonneg k)) hCH_nn) (by positivity))
  refine ⟨C_tot, hC_tot_nn, fun {J₀} hJ₀ ns => ?_⟩
  have hd₀_nn : 0 ≤ coarseMeshDiam hl hJ₀ := coarseMeshDiam_nonneg hl hJ₀
  have hd₀_le_2a : coarseMeshDiam hl hJ₀ ≤ 2 * a := by
    unfold coarseMeshDiam
    refine Finset.sup'_le _ _ fun α _ => ?_
    rw [width_eq_coarseEndpoint_sub hl hJ₀ α]
    have h1 := coarseEndpoint_mem hl hJ₀ α.val α.isLt.le
    have h2 := coarseEndpoint_mem hl hJ₀ (α.val + 1) α.isLt
    linarith [h1.1, h2.2]
  have hsplit : coarseCactusOnBasis hl hJ₀ T ns - nativeCactusOnBasis hl T ns =
      (coarseCactusOnBasis hl hJ₀ T ns - nativeCactusCellOnBasis hl hJ₀ T ns) +
      (nativeCactusCellOnBasis hl hJ₀ T ns - nativeCactusOnBasis hl T ns) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- Term 1: `O(d₀²)` array discrepancy via `cactusArrayVal_sub_nativeCactusCellArray_supSliceL1_le`
  have hterm1 : ‖coarseCactusOnBasis hl hJ₀ T ns - nativeCactusCellOnBasis hl hJ₀ T ns‖ ≤
      C_arr * (2 * a) * (qHermiteConst lam) ^ k * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
    have hdiff_eq : coarseCactusOnBasis hl hJ₀ T ns - nativeCactusCellOnBasis hl hJ₀ T ns =
        ((J₀ : ℂ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
          (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
            (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs) := by
      unfold coarseCactusOnBasis nativeCactusCellOnBasis
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun αs _ => by ring
    rw [hdiff_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ αs : Fin k → Fin J₀,
          (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
            (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs)‖ ≤
        ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) *
          ∑ αs : Fin k → Fin J₀, ‖cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun αs _ => ?_)
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hp : (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) =
          ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hp]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (coarseCellAvg_abs_le hl hJ₀ (qHermiteBasis hl (ns i)) (αs i)).trans (qHermiteBasis_norm_le hl (ns i))
    have hprod_le3 : (∏ i : Fin k, ((ns i : ℝ) + 1)) ≤ ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3 :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]) (by omega)
    calc ((J₀ : ℝ) ^ k)⁻¹ * ‖∑ αs, _‖
        ≤ ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) *
            (((J₀ : ℝ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
              ‖cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs‖) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((J₀ : ℝ) ^ k)⁻¹)
          linarith
      _ ≤ ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) * (C_arr * (coarseMeshDiam hl hJ₀) ^ 2) :=
          mul_le_mul_of_nonneg_left ((avg_L1_le_supSliceL1 hJ₀ hk _).trans (hC_arr hJ₀)) (by positivity)
      _ ≤ ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * (C_arr * ((2 * a) * coarseMeshDiam hl hJ₀)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_le3 (by positivity))
            (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hd₀_le_2a hd₀_nn) hC_arr_nn)
            (by positivity) (by positivity)
      _ = C_arr * (2 * a) * (qHermiteConst lam) ^ k * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by ring
  -- Term 2: `O(d₀)` test-function cell approximation via `nativeCactusVal_sub_le_bounded` + `orthoQHermite_sub_coarseStepAvg_le`
  have hterm2 : ‖nativeCactusCellOnBasis hl hJ₀ T ns - nativeCactusOnBasis hl T ns‖ ≤
      nativeCactusBoundConst hl T * (k : ℝ) * C_H * (qHermiteConst lam) ^ (k - 1) *
        (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
    rw [nativeCactusCellOnBasis_eq_val_stepAvg hl hJ₀ T ns]
    unfold nativeCactusOnBasis
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hbd := nativeCactusVal_sub_le_bounded hl T
      (fun i x => orthoQHermite lam (ns i) x)
      (fun i x => coarseStepAvg hl hJ₀ (qHermiteBasis hl (ns i)) x)
      (fun i => qHermiteConst lam * ((ns i : ℝ) + 1))
      (fun i => C_H * ((ns i : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀)
      (fun i => (orthoQHermite_continuous lam (ns i)).aestronglyMeasurable)
      (fun i => (coarseStepAvg_measurable hl hJ₀ (qHermiteBasis hl (ns i))).aestronglyMeasurable)
      (fun i => by positivity)
      (fun i => by positivity)
      (fun i x hx => orthoQHermite_abs_le hl (ns i) ⟨hx.1.le, hx.2⟩)
      (fun i x hx => (coarseStepAvg_abs_le hl hJ₀ (qHermiteBasis hl (ns i)) hx).trans (qHermiteBasis_norm_le hl (ns i)))
      (fun i x hx => (orthoQHermite_sub_coarseStepAvg_le hl hJ₀ (ns i) hx).trans_eq (by dsimp only [C_H, a]; ring))
    refine hbd.trans ?_
    have hsum_le : (∑ i : Fin k, (C_H * ((ns i : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀) *
          ∏ j ∈ Finset.univ.erase i, (qHermiteConst lam * ((ns j : ℝ) + 1))) ≤
        (k : ℝ) * C_H * (qHermiteConst lam) ^ (k - 1) * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
      have hterm_i : ∀ i : Fin k,
          (C_H * ((ns i : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀) *
            ∏ j ∈ Finset.univ.erase i, (qHermiteConst lam * ((ns j : ℝ) + 1)) ≤
          C_H * (qHermiteConst lam) ^ (k - 1) * (∏ j : Fin k, ((ns j : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
        intro i
        have herase_card : (Finset.univ.erase i).card = k - 1 := by simp
        have hpe : (∏ j ∈ Finset.univ.erase i, (qHermiteConst lam * ((ns j : ℝ) + 1))) =
            (qHermiteConst lam) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, herase_card]
        rw [hpe]
        have hle3 : (∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1)) ≤
            ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1) ^ 3 :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
            le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns j)]) (by omega)
        have hfull_prod : ((ns i : ℝ) + 1) ^ 3 * ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1) ^ 3 =
            ∏ j : Fin k, ((ns j : ℝ) + 1) ^ 3 :=
          Finset.mul_prod_erase Finset.univ (fun j => ((ns j : ℝ) + 1) ^ 3) (Finset.mem_univ i)
        calc (C_H * ((ns i : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀) *
              ((qHermiteConst lam) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1))
            ≤ (C_H * ((ns i : ℝ) + 1) ^ 3 * coarseMeshDiam hl hJ₀) *
              ((qHermiteConst lam) ^ (k - 1) * ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle3 (by positivity)) (by positivity)
          _ = C_H * (qHermiteConst lam) ^ (k - 1) *
              (((ns i : ℝ) + 1) ^ 3 * ∏ j ∈ Finset.univ.erase i, ((ns j : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by ring
          _ = C_H * (qHermiteConst lam) ^ (k - 1) * (∏ j : Fin k, ((ns j : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
              rw [hfull_prod]
      calc ∑ i : Fin k, _
          ≤ ∑ _i : Fin k, (C_H * (qHermiteConst lam) ^ (k - 1) * (∏ j : Fin k, ((ns j : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀) :=
            Finset.sum_le_sum fun i _ => hterm_i i
        _ = (k : ℝ) * C_H * (qHermiteConst lam) ^ (k - 1) * (∏ j : Fin k, ((ns j : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by
            simp; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_le (nativeCactusBoundConst_nonneg hl T)
    linarith
  calc _ ≤ _ + _ := add_le_add hterm1 hterm2
    _ = C_tot * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * coarseMeshDiam hl hJ₀ := by dsimp only [C_tot]; ring

/-- Summability of the 1D `p`-series `∑' n, ((n + 1)⁻¹)^68` (matching `sobolevWeight` at `s = 37`
against cubic `((n + 1)^3)^2`). -/
theorem summable_inv_pow_68 : Summable (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 68) := by
  have h := (Real.summable_nat_pow_inv (p := 68)).mpr (by norm_num : 1 < 68)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => by simp [inv_pow]

theorem summable_prod_inv_pow_68 (k : ℕ) :
    Summable (fun ns : Fin k → ℕ => ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 68) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ m ihm =>
      have hprod := summable_inv_pow_68.mul_of_nonneg ihm
        (fun _ => by positivity) (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).summable_iff]
      refine hprod.congr fun p => by
        simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Individual `H^{-37}` squared weak error `‖Φ_{T,j}^{coarse} - Φ_T^{native}‖_{H^{-37}}^2`
for a single rooted cactus `T : RootedCactus k`. -/
def individualCactusWeakNormSq {lam : ℝ} (hl : 0 < lam) (j k : ℕ) (T : RootedCactus k) : ℝ :=
  ∑' ns : Fin k → ℕ,
    sobolevWeight k ns * ‖coarseCactusOnBasis hl (Nat.two_pow_pos j) T ns - nativeCactusOnBasis hl T ns‖ ^ 2

/-- Individual `H^{-37}` weak error `‖Φ_{T,j}^{coarse} - Φ_T^{native}‖_{H^{-37}}`. -/
def individualCactusWeakError {lam : ℝ} (hl : 0 < lam) (j k : ℕ) (T : RootedCactus k) : ℝ :=
  Real.sqrt (individualCactusWeakNormSq hl j k T)

theorem individualCactusWeakError_nonneg {lam : ℝ} (hl : 0 < lam) (j k : ℕ) (T : RootedCactus k) :
    0 ≤ individualCactusWeakError hl j k T :=
  Real.sqrt_nonneg _

/-- **Gate 1 Q6 Transfer #1 (Main Individual Cactus Bound):**
for EVERY degree `k ≥ 1` and EVERY individual rooted cactus `T : RootedCactus k`,
`‖Φ_{T,j}^{coarse} - Φ_T^{native}‖_{H^{-37}} ≤ C_T * d_{0,j}`. -/
theorem individualCactusWeakError_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : 0 < k) (T : RootedCactus k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      individualCactusWeakError hl j k T ≤ C * coarseMeshDiam hl (Nat.two_pow_pos j) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := coarseCactusOnBasis_sub_nativeCactusOnBasis_le hl hk T
  let S68 : ℝ := ∑' ns : Fin k → ℕ, ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 68
  have hS68_nn : 0 ≤ S68 := tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨C₀ * Real.sqrt S68, mul_nonneg hC₀_nn (Real.sqrt_nonneg _), fun j => ?_⟩
  let d₀ := coarseMeshDiam hl (Nat.two_pow_pos j)
  have hd₀_nn : 0 ≤ d₀ := coarseMeshDiam_nonneg hl (Nat.two_pow_pos j)
  have hterm : ∀ ns : Fin k → ℕ,
      sobolevWeight k ns * ‖coarseCactusOnBasis hl (Nat.two_pow_pos j) T ns - nativeCactusOnBasis hl T ns‖ ^ 2 ≤
        (C₀ * d₀) ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 68 := by
    intro ns
    have hbd := hC₀ (Nat.two_pow_pos j) ns
    have hsq : ‖coarseCactusOnBasis hl (Nat.two_pow_pos j) T ns - nativeCactusOnBasis hl T ns‖ ^ 2 ≤
        (C₀ * d₀) ^ 2 * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 6 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      have h2 : (C₀ * (∏ i : Fin k, ((ns i : ℝ) + 1) ^ 3) * d₀) ^ 2 =
          (C₀ * d₀) ^ 2 * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 6 := by
        rw [mul_pow, mul_pow, ← Finset.prod_pow]
        have hp : (∏ i : Fin k, (((ns i : ℝ) + 1) ^ 3) ^ 2) = ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 6 :=
          Finset.prod_congr rfl fun i _ => by rw [← pow_mul]
        rw [hp]; ring
      linarith
    have hw_nn : 0 ≤ sobolevWeight k ns := Finset.prod_nonneg fun _ _ => by positivity
    calc sobolevWeight k ns * ‖_‖ ^ 2
        ≤ sobolevWeight k ns * ((C₀ * d₀) ^ 2 * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 6) :=
          mul_le_mul_of_nonneg_left hsq hw_nn
      _ = (C₀ * d₀) ^ 2 * (sobolevWeight k ns * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 6) := by ring
      _ = (C₀ * d₀) ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 68 := by
          congr 1; unfold sobolevWeight coarseWeakSobolevExp
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpos : (0 : ℝ) < (ns i : ℝ) + 1 := by positivity
          rw [show 2 * 37 = 68 + 6 by decide, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hpos.ne', one_pow, mul_one]
  have hsum_maj : Summable (fun ns : Fin k → ℕ => (C₀ * d₀) ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 68) :=
    (summable_prod_inv_pow_68 k).mul_left ((C₀ * d₀) ^ 2)
  have hsum_act : Summable (fun ns : Fin k → ℕ =>
      sobolevWeight k ns * ‖coarseCactusOnBasis hl (Nat.two_pow_pos j) T ns - nativeCactusOnBasis hl T ns‖ ^ 2) :=
    hsum_maj.of_nonneg_of_le (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)) hterm
  have htsum_le : individualCactusWeakNormSq hl j k T ≤ (C₀ * d₀) ^ 2 * S68 := by
    unfold individualCactusWeakNormSq
    exact (hsum_act.tsum_le_tsum hterm hsum_maj).trans_eq tsum_mul_left
  unfold individualCactusWeakError
  calc Real.sqrt (individualCactusWeakNormSq hl j k T)
      ≤ Real.sqrt ((C₀ * d₀) ^ 2 * S68) := Real.sqrt_le_sqrt htsum_le
    _ = Real.sqrt ((C₀ * d₀) ^ 2) * Real.sqrt S68 := Real.sqrt_mul (sq_nonneg _) S68
    _ = (C₀ * d₀) * Real.sqrt S68 := by rw [Real.sqrt_sq (mul_nonneg hC₀_nn hd₀_nn)]
    _ = C₀ * Real.sqrt S68 * d₀ := by ring

/-- Pinched coarse rooted-cactus functional identifying two slots `p, q : Fin k` (with the
redundant factor `J₀` exposed by the repeated middle coordinate). -/
def pinchedCoarseCactusOnBasis {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (T : RootedCactus k) (p q : Fin k) (ns : Fin k → ℕ) : ℂ :=
  ((J₀ : ℂ) ^ (k - 1))⁻¹ * ∑ αs : Fin k → Fin J₀,
    if αs p = αs q then
      (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
        cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs
    else 0

/-- Pinched native cell-averaged rooted-cactus functional identifying slots `p, q : Fin k`. -/
def pinchedNativeCellAvgOnBasis {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) {k : ℕ}
    (T : RootedCactus k) (p q : Fin k) (ns : Fin k → ℕ) : ℂ :=
  ((J₀ : ℂ) ^ (k - 1))⁻¹ * ∑ αs : Fin k → Fin J₀,
    if αs p = αs q then
      (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
        nativeCactusCellArray hl hJ₀ T αs
    else 0

/-- Pinched `H^{-37}` squared discrepancy between `pinchedCoarseCactusOnBasis` and `pinchedNativeCellAvgOnBasis`. -/
def pinchedCactusWeakNormSq {lam : ℝ} (hl : 0 < lam) (j k : ℕ) (T : RootedCactus k) (p q : Fin k) : ℝ :=
  ∑' ns : Fin k → ℕ,
    sobolevWeight k ns *
      ‖pinchedCoarseCactusOnBasis hl (Nat.two_pow_pos j) T p q ns -
        pinchedNativeCellAvgOnBasis hl (Nat.two_pow_pos j) T p q ns‖ ^ 2

/-- Pinched `H^{-37}` discrepancy `‖Φ_{T,p=q,j}^{coarse} - Φ_{T,p=q,j}^{native,cell}‖_{H^{-37}}`. -/
def pinchedCactusWeakError {lam : ℝ} (hl : 0 < lam) (j k : ℕ) (T : RootedCactus k) (p q : Fin k) : ℝ :=
  Real.sqrt (pinchedCactusWeakNormSq hl j k T p q)

/-- **Gate 1 Q6 Transfer #1 (Connected-Pinch `J₀ d₀²` Bound):**
for every `k ≥ 1`, every `T : RootedCactus k`, and every pair of pinched slots `p, q : Fin k`,
`pinchedCactusWeakError hl j k T p q ≤ C_T * (2 ^ j : ℝ) * d_{0,j}^2`. -/
theorem pinchedCactusWeakError_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : 0 < k)
    (T : RootedCactus k) (p q : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      pinchedCactusWeakError hl j k T p q ≤
        C * ((2 ^ j : ℕ) : ℝ) * (coarseMeshDiam hl (Nat.two_pow_pos j)) ^ 2 := by
  obtain ⟨C_arr, hC_arr_nn, hC_arr⟩ := cactusArrayVal_sub_nativeCactusCellArray_supSliceL1_le hl hk T
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let S72 : ℝ := ∑' ns : Fin k → ℕ, ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72
  have hS72_nn : 0 ≤ S72 := tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  let C_pin : ℝ := C_arr * (qHermiteConst lam) ^ k * Real.sqrt S72
  refine ⟨C_pin, mul_nonneg (mul_nonneg hC_arr_nn (by positivity)) (Real.sqrt_nonneg _), fun j => ?_⟩
  let J₀ := 2 ^ j
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos j
  let d₀ := coarseMeshDiam hl hJ₀
  have hpt : ∀ ns : Fin k → ℕ,
      ‖pinchedCoarseCactusOnBasis hl hJ₀ T p q ns - pinchedNativeCellAvgOnBasis hl hJ₀ T p q ns‖ ≤
        (C_arr * (qHermiteConst lam) ^ k * (J₀ : ℝ) * d₀ ^ 2) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by
    intro ns
    have hdiff : pinchedCoarseCactusOnBasis hl hJ₀ T p q ns - pinchedNativeCellAvgOnBasis hl hJ₀ T p q ns =
        ((J₀ : ℂ) ^ (k - 1))⁻¹ * ∑ αs : Fin k → Fin J₀,
          if αs p = αs q then
            (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
              (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs)
          else 0 := by
      unfold pinchedCoarseCactusOnBasis pinchedNativeCellAvgOnBasis
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun αs _ => by split_ifs <;> ring
    rw [hdiff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ αs : Fin k → Fin J₀,
          if αs p = αs q then
            (∏ i : Fin k, (coarseCellAvg hl hJ₀ (qHermiteBasis hl (ns i)) (αs i) : ℂ)) *
              (cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs)
          else 0‖ ≤
        ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) *
          ∑ αs : Fin k → Fin J₀, ‖cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun αs _ => ?_)
      split_ifs
      · rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hp : (qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1) =
            ∏ i : Fin k, (qHermiteConst lam * ((ns i : ℝ) + 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hp]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (coarseCellAvg_abs_le hl hJ₀ (qHermiteBasis hl (ns i)) (αs i)).trans (qHermiteBasis_norm_le hl (ns i))
      · rw [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
    have hpow : ((J₀ : ℝ) ^ (k - 1))⁻¹ = (J₀ : ℝ) * ((J₀ : ℝ) ^ k)⁻¹ := by
      have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
      have hkp : (J₀ : ℝ) ^ k = (J₀ : ℝ) * (J₀ : ℝ) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [hkp, mul_inv, ← mul_assoc, mul_inv_cancel₀ hJ₀ne, one_mul]
    calc ((J₀ : ℝ) ^ (k - 1))⁻¹ * ‖∑ αs, _‖
        ≤ ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) *
            ((J₀ : ℝ) * (((J₀ : ℝ) ^ k)⁻¹ * ∑ αs : Fin k → Fin J₀,
              ‖cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs - nativeCactusCellArray hl hJ₀ T αs‖)) := by
          rw [hpow]
          exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
      _ ≤ ((qHermiteConst lam) ^ k * ∏ i : Fin k, ((ns i : ℝ) + 1)) *
            ((J₀ : ℝ) * (C_arr * d₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((avg_L1_le_supSliceL1 hJ₀ hk _).trans (hC_arr hJ₀)) (Nat.cast_nonneg J₀))
            (by positivity)
      _ = (C_arr * (qHermiteConst lam) ^ k * (J₀ : ℝ) * d₀ ^ 2) * ∏ i : Fin k, ((ns i : ℝ) + 1) := by ring
  let K0 : ℝ := C_arr * (qHermiteConst lam) ^ k * (J₀ : ℝ) * d₀ ^ 2
  have hK0_nn : 0 ≤ K0 := by positivity
  have hterm : ∀ ns : Fin k → ℕ,
      sobolevWeight k ns *
          ‖pinchedCoarseCactusOnBasis hl hJ₀ T p q ns - pinchedNativeCellAvgOnBasis hl hJ₀ T p q ns‖ ^ 2 ≤
        K0 ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72 := by
    intro ns
    have hsq : ‖pinchedCoarseCactusOnBasis hl hJ₀ T p q ns - pinchedNativeCellAvgOnBasis hl hJ₀ T p q ns‖ ^ 2 ≤
        K0 ^ 2 * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt ns) 2
      rw [mul_pow, ← Finset.prod_pow] at h1; exact h1
    have hw_nn : 0 ≤ sobolevWeight k ns := Finset.prod_nonneg fun _ _ => by positivity
    calc sobolevWeight k ns * ‖_‖ ^ 2
        ≤ sobolevWeight k ns * (K0 ^ 2 * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hsq hw_nn
      _ = K0 ^ 2 * (sobolevWeight k ns * ∏ i : Fin k, ((ns i : ℝ) + 1) ^ 2) := by ring
      _ = K0 ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72 := by
          congr 1; unfold sobolevWeight coarseWeakSobolevExp
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpos : (0 : ℝ) < (ns i : ℝ) + 1 := by positivity
          rw [show 2 * 37 = 72 + 2 by decide, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hpos.ne', one_pow, mul_one]
  have hsum_maj : Summable (fun ns : Fin k → ℕ => K0 ^ 2 * ∏ i : Fin k, (((ns i : ℝ) + 1)⁻¹) ^ 72) :=
    (summable_prod_inv_pow_72 k).mul_left (K0 ^ 2)
  have hsum_act : Summable (fun ns : Fin k → ℕ =>
      sobolevWeight k ns *
        ‖pinchedCoarseCactusOnBasis hl hJ₀ T p q ns - pinchedNativeCellAvgOnBasis hl hJ₀ T p q ns‖ ^ 2) :=
    hsum_maj.of_nonneg_of_le (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)) hterm
  have htsum_le : pinchedCactusWeakNormSq hl j k T p q ≤ K0 ^ 2 * S72 := by
    unfold pinchedCactusWeakNormSq
    exact (hsum_act.tsum_le_tsum hterm hsum_maj).trans_eq tsum_mul_left
  unfold pinchedCactusWeakError
  calc Real.sqrt (pinchedCactusWeakNormSq hl j k T p q)
      ≤ Real.sqrt (K0 ^ 2 * S72) := Real.sqrt_le_sqrt htsum_le
    _ = K0 * Real.sqrt S72 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0_nn]
    _ = C_pin * ((2 ^ j : ℕ) : ℝ) * (coarseMeshDiam hl (Nat.two_pow_pos j)) ^ 2 := by
        dsimp only [C_pin, K0, J₀, d₀]; ring

/-- **Square-Root Edge Lower Bound (`BohrBeyPotential`):**
for the outermost quantile cell, `J₀⁻¹ ≤ C * d₀^{3/2}`, so `J₀ * d₀ → ∞`. -/
theorem inv_J0_le_meshDiam_rpow {lam : ℝ} (hl : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      (J₀ : ℝ)⁻¹ ≤ C * (coarseMeshDiam hl hJ₀) ^ (3 / 2 : ℝ) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hcomp : IsCompact (Set.Icc (-a) a) := isCompact_Icc
  have hne : (Set.Icc (-a) a).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x_max, _, hmax⟩ := hcomp.exists_isMaxOn hne (bohr_raw_q_profile_smooth hl).continuous.continuousOn
  let M_P : ℝ := max 1 (bohrRawQProfile lam x_max)
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_top : ℝ := M_P * Real.sqrt (2 * a) / (2 * Real.pi)
  have hCtop_pos : 0 < C_top := by positivity
  refine ⟨(2 / 3 : ℝ) * C_top, by positivity, fun {J₀} hJ₀ => ?_⟩
  let α_top : Fin J₀ := ⟨J₀ - 1, Nat.sub_lt hJ₀ Nat.one_pos⟩
  let qL : ℝ := coarseEndpoint hl hJ₀ α_top.val α_top.isLt.le
  have hqR : coarseEndpoint hl hJ₀ (α_top.val + 1) α_top.isLt = a := by
    have heq : α_top.val + 1 = J₀ := Nat.sub_add_cancel hJ₀
    convert coarseEndpoint_top hl hJ₀
  have hqL_mem : qL ∈ Set.Icc (-a) a := coarseEndpoint_mem hl hJ₀ α_top.val α_top.isLt.le
  have hqL_le : qL ≤ a := hqL_mem.2
  let h_top : ℝ := a - qL
  have hhtop_nn : 0 ≤ h_top := sub_nonneg.mpr hqL_le
  have hhtop_le_d0 : h_top ≤ coarseMeshDiam hl hJ₀ := by
    have h1 := width_le_coarseMeshDiam hl hJ₀ α_top
    rw [width_eq_coarseEndpoint_sub hl hJ₀ α_top, hqR] at h1
    exact h1
  have hmass : (J₀ : ℝ)⁻¹ = ∫ x in qL..a, bohrRawQDensity lam x := by
    have hm := coarseCellAvg_mass_one hl hJ₀ α_top
    rw [hqR] at hm
    have hJ₀ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
    calc (J₀ : ℝ)⁻¹ = (J₀ : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ = (J₀ : ℝ)⁻¹ * ((J₀ : ℝ) * ∫ x in qL..a, bohrRawQDensity lam x) := by rw [← hm]
      _ = ∫ x in qL..a, bohrRawQDensity lam x := by rw [← mul_assoc, inv_mul_cancel₀ hJ₀ne, one_mul]
  have hcont_d : Continuous (bohrRawQDensity lam) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth hl).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hpt_le : ∀ x ∈ Set.Icc qL a, bohrRawQDensity lam x ≤ C_top * Real.sqrt (a - x) := by
    intro x hx
    have hxI : x ∈ Set.Icc (-a) a := ⟨hqL_mem.1.trans hx.1, hx.2⟩
    have hprof : bohrRawQProfile lam x ≤ M_P := (hmax hxI).trans (le_max_right _ _)
    have hprof_nn : 0 ≤ bohrRawQProfile lam x := (bohr_raw_q_profile_positive hl (abs_le.mpr hxI)).le
    have hax_nn : 0 ≤ a - x := sub_nonneg.mpr hx.2
    have hax2_le : a + x ≤ 2 * a := by linarith [hxI.2]
    have hsq_eq : Real.sqrt (a ^ 2 - x ^ 2) = Real.sqrt (a - x) * Real.sqrt (a + x) := by
      rw [show a ^ 2 - x ^ 2 = (a - x) * (a + x) by ring, Real.sqrt_mul hax_nn]
    unfold bohrRawQDensity
    change bohrRawQProfile lam x * Real.sqrt (a ^ 2 - x ^ 2) / (2 * Real.pi) ≤ C_top * Real.sqrt (a - x)
    rw [hsq_eq]
    have h1 : bohrRawQProfile lam x * (Real.sqrt (a - x) * Real.sqrt (a + x)) ≤
        M_P * (Real.sqrt (a - x) * Real.sqrt (2 * a)) :=
      mul_le_mul hprof (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax2_le) (Real.sqrt_nonneg _))
        (by positivity) hMP_pos.le
    calc bohrRawQProfile lam x * (Real.sqrt (a - x) * Real.sqrt (a + x)) / (2 * Real.pi)
        ≤ M_P * (Real.sqrt (a - x) * Real.sqrt (2 * a)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = C_top * Real.sqrt (a - x) := by dsimp only [C_top]; ring
  have hint_le : (∫ x in qL..a, bohrRawQDensity lam x) ≤
      C_top * ∫ x in qL..a, Real.sqrt (a - x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hqL_le (hcont_d.intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      hpt_le
  have hint_sqrt : (∫ x in qL..a, Real.sqrt (a - x)) = (2 / 3 : ℝ) * h_top ^ (3 / 2 : ℝ) := by
    have hsub : (∫ x in qL..a, Real.sqrt (a - x)) = ∫ u in (0 : ℝ)..h_top, Real.sqrt u := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u => Real.sqrt u) a (a := qL) (b := a)
      simpa [h_top] using hcomp
    rw [hsub]
    have hpow_eq : (fun u : ℝ => Real.sqrt u) = fun u => u ^ (1 / 2 : ℝ) := by
      funext u; exact Real.sqrt_eq_rpow u
    rw [hpow_eq, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0), sub_zero]
    norm_num; ring
  have hrpow_mono : h_top ^ (3 / 2 : ℝ) ≤ (coarseMeshDiam hl hJ₀) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hhtop_nn hhtop_le_d0 (by norm_num)
  calc (J₀ : ℝ)⁻¹ = ∫ x in qL..a, bohrRawQDensity lam x := hmass
    _ ≤ C_top * ∫ x in qL..a, Real.sqrt (a - x) := hint_le
    _ = ((2 / 3 : ℝ) * C_top) * h_top ^ (3 / 2 : ℝ) := by rw [hint_sqrt]; ring
    _ ≤ ((2 / 3 : ℝ) * C_top) * (coarseMeshDiam hl hJ₀) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_mono (by positivity)

/-- Consequence of the square-root edge lower bound: `2^j * d_{0,j} → ∞` as `j → ∞`, so every
`C * d_{0,j}` is eventually absorbed by the existing `(2^j) * d_{0,j}^2` term. -/
theorem J0_mul_meshDiam_tendsto_atTop {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ) * coarseMeshDiam hl (Nat.two_pow_pos j)) atTop atTop := by
  obtain ⟨C, hC_pos, hC⟩ := inv_J0_le_meshDiam_rpow hl
  have hJ₀_top : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd0_pos : ∀ j : ℕ, 0 < coarseMeshDiam hl (Nat.two_pow_pos j) := fun j => by
    have h1 := hC (Nat.two_pow_pos j)
    have hpos_lhs : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos j))
    by_contra hle; push_neg at hle
    have h0 : coarseMeshDiam hl (Nat.two_pow_pos j) = 0 := le_antisymm hle (coarseMeshDiam_nonneg hl _)
    rw [h0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero] at h1
    linarith
  have hd0_zero : Tendsto (fun j : ℕ => coarseMeshDiam hl (Nat.two_pow_pos j)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hJ₀_top
    have hinv := (hpow.inv_tendsto_atTop.congr fun j =>
      (Real.rpow_neg (Nat.cast_nonneg _) (2 / 3 : ℝ)).symm).const_mul (quantileWidthConst hl)
    rw [mul_zero] at hinv
    exact squeeze_zero (fun j => coarseMeshDiam_nonneg hl _) (fun j => coarseMeshDiam_le hl _) hinv
  have hsqrt_inv_top : Tendsto (fun j : ℕ => C⁻¹ * (Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)))⁻¹) atTop atTop := by
    have hsq_zero : Tendsto (fun j : ℕ => Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j))) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).comp hd0_zero
    have hinv_top : Tendsto (fun j : ℕ => (Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hsq_zero (Eventually.of_forall fun j => Real.sqrt_pos.mpr (hd0_pos j)))
    exact Tendsto.const_mul_atTop (inv_pos.mpr hC_pos) hinv_top
  refine tendsto_atTop_mono (fun j => ?_) hsqrt_inv_top
  have hJ0p : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos j)
  have hd0p : 0 < coarseMeshDiam hl (Nat.two_pow_pos j) := hd0_pos j
  have h1 := hC (Nat.two_pow_pos j)
  have h32 : (coarseMeshDiam hl (Nat.two_pow_pos j)) ^ (3 / 2 : ℝ) =
      coarseMeshDiam hl (Nat.two_pow_pos j) * Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hd0p.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  rw [h32] at h1
  have h2 : (1 : ℝ) ≤ C * (((2 ^ j : ℕ) : ℝ) * coarseMeshDiam hl (Nat.two_pow_pos j)) *
      Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)) := by
    have hm := mul_le_mul_of_nonneg_left h1 hJ0p.le
    rw [mul_inv_cancel₀ hJ0p.ne'] at hm
    linarith
  have hsqp : 0 < Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)) := Real.sqrt_pos.mpr hd0p
  calc C⁻¹ * (Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)))⁻¹
      = (C * Real.sqrt (coarseMeshDiam hl (Nat.two_pow_pos j)))⁻¹ := by rw [mul_inv, mul_comm]
    _ ≤ ((2 ^ j : ℕ) : ℝ) * coarseMeshDiam hl (Nat.two_pow_pos j) := by
        rw [inv_le_iff_one_le_mul₀' (mul_pos hC_pos hsqp)]
        linarith

/-- Canonical inhabitant of `RootedCactus k` for every `k : ℕ`. -/
def defaultRootedCactus : (k : ℕ) → RootedCactus k
  | 0 => .empty
  | m + 1 => singleBlockCactus m

/-- Finite maximum of individual `H^{-37}` rooted-cactus weak errors over all degrees
`1 ≤ k ≤ coarseCensusMaxDeg` (`= 12`) and all `T : RootedCactus k`. -/
def maxIndividualCactusWeakError {lam : ℝ} (hl : 0 < lam) (j : ℕ) : ℝ :=
  (Finset.Icc 1 coarseCensusMaxDeg).sup' ⟨1, by decide⟩ fun k =>
    Finset.univ.sup' ⟨defaultRootedCactus k, Finset.mem_univ _⟩
      (fun T : RootedCactus k => individualCactusWeakError hl j k T)

theorem maxIndividualCactusWeakError_le {lam : ℝ} (hl : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      maxIndividualCactusWeakError hl j ≤ C * coarseMeshDiam hl (Nat.two_pow_pos j) := by
  have hdeg : ∀ k ∈ Finset.Icc 1 coarseCensusMaxDeg, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ j : ℕ,
      (Finset.univ.sup' ⟨defaultRootedCactus k, Finset.mem_univ _⟩
        fun T : RootedCactus k => individualCactusWeakError hl j k T) ≤
        Ck * coarseMeshDiam hl (Nat.two_pow_pos j) := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    choose CT hCT_nn hCT using fun T : RootedCactus k => individualCactusWeakError_le hl hkpos T
    refine ⟨∑ T : RootedCactus k, CT T, Finset.sum_nonneg fun T _ => hCT_nn T, fun j => ?_⟩
    rw [Finset.sup'_le_iff]
    intro T _
    exact (hCT T j).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun T' _ => hCT_nn T') (Finset.mem_univ T))
      (coarseMeshDiam_nonneg hl (Nat.two_pow_pos j)))
  have hdeg' : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ (k ∈ Finset.Icc 1 coarseCensusMaxDeg → ∀ j : ℕ,
      (Finset.univ.sup' ⟨defaultRootedCactus k, Finset.mem_univ _⟩
        fun T : RootedCactus k => individualCactusWeakError hl j k T) ≤
        Ck * coarseMeshDiam hl (Nat.two_pow_pos j)) := by
    intro k
    by_cases hk : k ∈ Finset.Icc 1 coarseCensusMaxDeg
    · obtain ⟨Ck, hCk, hspec⟩ := hdeg k hk; exact ⟨Ck, hCk, fun _ => hspec⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose Ck hCk_nn hCk using hdeg'
  refine ⟨∑ k ∈ Finset.Icc 1 coarseCensusMaxDeg, Ck k, Finset.sum_nonneg fun k _ => hCk_nn k, fun j => ?_⟩
  unfold maxIndividualCactusWeakError
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact (hCk k hk j).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k' _ => hCk_nn k') hk)
    (coarseMeshDiam_nonneg hl (Nat.two_pow_pos j)))

/-- Literal expanded deterministic defect adding `maxIndividualCactusWeakError` to `selectedEpsilonTotal`. -/
def expandedSelectedEpsilonTotal {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam) (i : ℕ) : ℝ :=
  max (selectedEpsilonTotal hl L i) (maxIndividualCactusWeakError hl (selectedStage hl L i))

/-- Literal expanded slow-schedule parameter driven by `expandedSelectedEpsilonTotal`. -/
def expandedSelectedTheta {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam) (i : ℕ) : ℝ :=
  slowScheduleTheta (expandedSelectedEpsilonTotal hl L i) (Quenched.dim (L.N i))

/-- **Exact Schedule Compatibility (Gate 1 Q6 Transfer #1):**
because `J₀ * d₀ → ∞`, adding the finite maximum of all individual `H^{-37}` cactus weak errors
through degree 12 leaves `selectedEpsilonTotal` (and therefore `selectedTheta`) IDENTICALLY
UNCHANGED for all sufficiently large `i`! -/
theorem expandedSelectedEpsilonTotal_eventually_eq {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam) :
    ∀ᶠ i in atTop, expandedSelectedEpsilonTotal hl L i = selectedEpsilonTotal hl L i := by
  obtain ⟨C, hC_nn, hC⟩ := maxIndividualCactusWeakError_le hl
  have hJd_top : Tendsto (fun i => ((2 ^ selectedStage hl L i : ℕ) : ℝ) *
      coarseMeshDiam hl (Nat.two_pow_pos (selectedStage hl L i))) atTop atTop :=
    (J0_mul_meshDiam_tendsto_atTop hl).comp (selectedStage_tendsto_atTop hl L)
  filter_upwards [hJd_top.eventually (eventually_ge_atTop C)] with i hge
  unfold expandedSelectedEpsilonTotal
  refine max_eq_left ?_
  let j := selectedStage hl L i
  let d₀ := coarseMeshDiam hl (Nat.two_pow_pos j)
  have hd₀_nn : 0 ≤ d₀ := coarseMeshDiam_nonneg hl (Nat.two_pow_pos j)
  have hle_quad : maxIndividualCactusWeakError hl j ≤ ((2 ^ j : ℕ) : ℝ) * d₀ ^ 2 := by
    calc maxIndividualCactusWeakError hl j ≤ C * d₀ := hC j
      _ ≤ (((2 ^ j : ℕ) : ℝ) * d₀) * d₀ := mul_le_mul_of_nonneg_right hge hd₀_nn
      _ = ((2 ^ j : ℕ) : ℝ) * d₀ ^ 2 := by ring
  exact hle_quad.trans (le_trans (le_max_right _ _) (le_max_left _ _))

theorem expandedSelectedTheta_eventually_eq {lam : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam) :
    ∀ᶠ i in atTop, expandedSelectedTheta hl L i = selectedTheta hl L i := by
  filter_upwards [expandedSelectedEpsilonTotal_eventually_eq hl L] with i heq
  unfold expandedSelectedTheta selectedTheta
  rw [heq]

end IndividualCactusWeakBounds

end SixBirdsBH.Replica.Gravitational.WallChart
