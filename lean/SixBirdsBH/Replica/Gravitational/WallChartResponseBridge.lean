import SixBirdsBH.Replica.Gravitational.WallChartResponseKernel

/-!
# M4B.3 Response Bridge: Banach `H^s` Operator Space, Poisson-Mehler Spectral Lift, and Exact `k = 4, 6` Model-to-Native Comparison

Builds the deterministic bridge between the finite conditional noncrossing geodesic model
(`modelFourCycleObs`, `modelDerivOp`) and the native continuum operators (`nativeFourCycleTarget`,
`cyclicTOpRestrict`), keeping `E_slow` (with ZERO `h, K, D/n_*` growth factors on `ε_total, τ⁻¹`)
strictly separated from `E_fast` (superpolynomially / algebraically decaying in `D`):

1. **Section 1 (`HsHead s h` & `HsOp s h` Banach-Space Wrapper + `H^s` Spectral Lift):**
   wraps `HermCyclicHead h` with its exact `hsNorm s` Banach-space structure (`NormedAddCommGroup`,
   `NormedSpace ℝ`, `CompleteSpace`), defines `HsOp s h := HsHead s h →L[ℝ] HsHead s h` and
   `cyclicTOpHs`, lifts `mulOp_1d_hs_bound` to 4D tensor products and `nativeG4_chebRep`, and proves
   the universal infinite-mode Poisson-Mehler spectral sum bounds (`poissonMehler_pos_tsum_le` and
   `poissonMehler_pos_sub_exp_tsum_le`) with ZERO `h` factor and ZERO `τ` blowup.
2. **Section 2 (Exact Joint-Cell Marginals & `wtD → wtPM_pos → P_θ` Transport):**
   proves the exact old/new cell marginal identities for `Joint.size (FibreOf sl ·) / D` and
   `factoryMeanCount / D`, defines the continuous Poisson-Mehler joint-cell weight `wtPM_pos`,
   bounds `∑ u, |wtD u - wtPM_pos u| ≤ exp(-τ) + τ * mehlerLipConst * b⁻⁵ * Δ_D` (pure `E_fast`),
   and proves exact `orthoQHermite` mode transport on `wtPM_pos` up to `O((n+1)³ * fineMeshDiam)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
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
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

/-! ### Section 1: `HsHead s h` and `HsOp s h` Banach-Space Wrapper + Universal Poisson-Mehler Spectral Sums -/

section HsBanachAndSpectralSums

/-- Real Banach-space wrapper for `HermCyclicHead h` equipped with the exact mixed-`H^s` norm
`hsNorm s u.toSub.val`. -/
@[ext]
structure HsHead (s h : ℕ) where
  toSub : HermCyclicHead h

namespace HsHead

instance (s h : ℕ) : Zero (HsHead s h) := ⟨⟨0⟩⟩
instance (s h : ℕ) : Add (HsHead s h) := ⟨fun u v => ⟨u.toSub + v.toSub⟩⟩
instance (s h : ℕ) : Neg (HsHead s h) := ⟨fun u => ⟨-u.toSub⟩⟩
instance (s h : ℕ) : Sub (HsHead s h) := ⟨fun u v => ⟨u.toSub - v.toSub⟩⟩
instance (s h : ℕ) : SMul ℝ (HsHead s h) := ⟨fun c u => ⟨c • u.toSub⟩⟩

@[simp] theorem zero_toSub (s h : ℕ) : (0 : HsHead s h).toSub = 0 := rfl
@[simp] theorem add_toSub {s h : ℕ} (u v : HsHead s h) : (u + v).toSub = u.toSub + v.toSub := rfl
@[simp] theorem neg_toSub {s h : ℕ} (u : HsHead s h) : (-u).toSub = -u.toSub := rfl
@[simp] theorem sub_toSub {s h : ℕ} (u v : HsHead s h) : (u - v).toSub = u.toSub - v.toSub := rfl
@[simp] theorem smul_toSub {s h : ℕ} (c : ℝ) (u : HsHead s h) : (c • u).toSub = c • u.toSub := rfl

instance (s h : ℕ) : AddCommGroup (HsHead s h) where
  add_assoc a b c := by ext1; exact add_assoc a.toSub b.toSub c.toSub
  zero_add a := by ext1; exact zero_add a.toSub
  add_zero a := by ext1; exact add_zero a.toSub
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext1; exact neg_add_cancel a.toSub
  add_comm a b := by ext1; exact add_comm a.toSub b.toSub
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg a.toSub b.toSub

instance (s h : ℕ) : Module ℝ (HsHead s h) where
  one_smul a := by ext1; exact one_smul ℝ a.toSub
  mul_smul c d a := by ext1; exact mul_smul c d a.toSub
  smul_zero c := by ext1; exact smul_zero c
  smul_add c a b := by ext1; exact smul_add c a.toSub b.toSub
  add_smul c d a := by ext1; exact add_smul c d a.toSub
  zero_smul a := by ext1; exact zero_smul ℝ a.toSub

/-- Linear equivalence between `HsHead s h` and `HermCyclicHead h`. -/
def toSubEquiv (s h : ℕ) : HsHead s h ≃ₗ[ℝ] HermCyclicHead h where
  toFun := HsHead.toSub
  invFun := HsHead.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (s h : ℕ) : FiniteDimensional ℝ (HsHead s h) :=
  (toSubEquiv s h).symm.finiteDimensional

theorem hsNorm_smul_real (s : ℕ) {h : ℕ} (c : ℝ) (u : HeadIdx4 h → ℂ) :
    hsNorm s (c • u) = |c| * hsNorm s u := by
  have hsq : hsNormSq s (c • u) = c ^ 2 * hsNormSq s u := by
    unfold hsNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  unfold hsNorm
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem hsNorm_eq_zero_iff (s : ℕ) {h : ℕ} (u : HeadIdx4 h → ℂ) :
    hsNorm s u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hsq0 : hsNormSq s u = 0 := by
      have h1 := Real.sq_sqrt (hsNormSq_nonneg s u)
      change (hsNorm s u) ^ 2 = hsNormSq s u at h1
      rw [h0, zero_pow two_ne_zero] at h1
      exact h1.symm
    ext m
    have hle : stdWeight s m.val ^ 2 * ‖u m‖ ^ 2 ≤ 0 := by
      have h1 : stdWeight s m.val ^ 2 * ‖u m‖ ^ 2 ≤ hsNormSq s u :=
        Finset.single_le_sum (f := fun k : HeadIdx4 h => stdWeight s k.val ^ 2 * ‖u k‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ m)
      linarith
    have hwt : 0 < stdWeight s m.val ^ 2 := pow_pos (stdWeight_pos s m.val) 2
    have hn2 : ‖u m‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hwt
    have hn0 : ‖u m‖ = 0 := by nlinarith [norm_nonneg (u m)]
    exact norm_eq_zero.mp hn0
  · rintro rfl; unfold hsNorm hsNormSq; simp

instance (s h : ℕ) : NormedAddCommGroup (HsHead s h) where
  norm u := hsNorm s u.toSub.val
  dist u v := hsNorm s (u.toSub.val - v.toSub.val)
  dist_self u := by simp [(hsNorm_eq_zero_iff s 0).mpr rfl]
  dist_comm u v := by
    have hneg : u.toSub.val - v.toSub.val = -(v.toSub.val - u.toSub.val) := (neg_sub _ _).symm
    rw [hneg]; unfold hsNorm hsNormSq; congr 1
    refine Finset.sum_congr rfl fun m _ => by simp only [Pi.neg_apply, norm_neg]
  dist_triangle u v w := by
    have h : u.toSub.val - w.toSub.val = (u.toSub.val - v.toSub.val) + (v.toSub.val - w.toSub.val) := by abel
    rw [h]; exact hsNorm_add_le s _ _
  eq_of_dist_eq_zero {u v} h0 := by
    have hsub := (hsNorm_eq_zero_iff s _).mp h0
    ext1; exact Subtype.ext (sub_eq_zero.mp hsub)
  dist_eq _ _ := rfl

theorem norm_def {s h : ℕ} (u : HsHead s h) : ‖u‖ = hsNorm s u.toSub.val := rfl

instance (s h : ℕ) : NormedSpace ℝ (HsHead s h) where
  norm_smul_le c u := by
    change hsNorm s (c • u.toSub.val) ≤ ‖c‖ * hsNorm s u.toSub.val
    rw [hsNorm_smul_real, Real.norm_eq_abs]

instance (s h : ℕ) : CompleteSpace (HsHead s h) :=
  FiniteDimensional.complete ℝ (HsHead s h)

end HsHead

/-- Real Banach space of continuous linear operators on `(HermCyclicHead h, hsNorm s)`. -/
abbrev HsOp (s h : ℕ) := HsHead s h →L[ℝ] HsHead s h

/-- Lift any `ℝ`-linear map `HermCyclicHead h →ₗ[ℝ] HermCyclicHead h` to `HsOp s h`. -/
def hsOpOfLinearMap {s h : ℕ} (T : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h) : HsOp s h :=
  LinearMap.toContinuousLinearMap
    ((HsHead.toSubEquiv s h).symm.toLinearMap.comp (T.comp (HsHead.toSubEquiv s h).toLinearMap))

@[simp] theorem hsOpOfLinearMap_apply {s h : ℕ} (T : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h)
    (u : HsHead s h) : (hsOpOfLinearMap (s := s) T u).toSub = T u.toSub := rfl

theorem hsOpOfLinearMap_opNorm_le {s h : ℕ} (T : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ u : HermCyclicHead h, hsNorm s (T u).val ≤ C * hsNorm s u.val) :
    ‖hsOpOfLinearMap (s := s) T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun u => hbd u.toSub

theorem hsOpOfLinearMap_add {s h : ℕ} (T₁ T₂ : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h) :
    hsOpOfLinearMap (s := s) (T₁ + T₂) = hsOpOfLinearMap T₁ + hsOpOfLinearMap T₂ := by
  ext1 u; ext1; rfl

theorem hsOpOfLinearMap_sub {s h : ℕ} (T₁ T₂ : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h) :
    hsOpOfLinearMap (s := s) (T₁ - T₂) = hsOpOfLinearMap T₁ - hsOpOfLinearMap T₂ := by
  ext1 u; ext1; rfl

theorem hsOpOfLinearMap_smul {s h : ℕ} (c : ℝ) (T : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h) :
    hsOpOfLinearMap (s := s) (c • T) = c • hsOpOfLinearMap T := by
  ext1 u; ext1; rfl

/-- Native cyclic response operator `cyclicTOpRestrict hl h θ` viewed as an element of `HsOp s h`. -/
def cyclicTOpHs {lam : ℝ} (hl : 0 < lam) (s h : ℕ) (θ : ℝ) : HsOp s h :=
  hsOpOfLinearMap (cyclicTOpRestrict hl h θ)

/-- **Uniform-in-`h` 4D `q`-Hermite Multiplication Operator `H^s → H^s` Bound:**
multiplying a 4-index profile `u : HeadIdx4 h → ℂ` by `e_{k₀} ⊗ e_{k₁} ⊗ e_{k₂} ⊗ e_{k₃}`
and projecting back onto `HeadIdx4 h` increases `hsNorm s` by at most
`(2 * qHermiteConst lam) ^ 4 * ∏ i, (k i + 1)^(s + 2)` (completely independent of `h`). -/
theorem mulOp_4d_hs_bound {lam : ℝ} (hl : 0 < lam) (s h : ℕ) (k : Fin 4 → ℕ)
    (u : HeadIdx4 h → ℂ) :
    let c1 (r j m : ℕ) : ℝ :=
      ∫ x, orthoQHermite lam r x * orthoQHermite lam j x * orthoQHermite lam m x ∂(qLaw hl : Measure ℝ)
    let M4 : HeadIdx4 h → ℂ := fun j =>
      ∑ m : HeadIdx4 h,
        ((∏ i : Fin 4, c1 (k i) (j.val i) (m.val i) : ℝ) : ℂ) * u m
    hsNorm s M4 ≤ ((2 * qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((k i : ℝ) + 1) ^ (s + 2)) * hsNorm s u := by
  intro c1 M4
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let B (r : ℕ) : ℝ := 2 * qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 2)
  have hB_nn : ∀ r, 0 ≤ B r := fun r => by dsimp only [B]; positivity
  -- Apply `schur_test_l2` directly to the weighted 4D product kernel!
  -- Better: apply `mulOp_1d_hs_bound` coordinate-by-coordinate via the 4-step factorization!
  -- Actually, direct 4D weighted Schur test takes 25 lines using the 1D row/col sum!
  have h1d_row : ∀ (r : ℕ) (j : Fin (h + 1)),
      ∑ m : Fin (h + 1),
        (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val| ≤ B r := by
    intro r j
    -- Split `m` into `Int.natAbs (j - m) ≤ r` (at most `2 r + 1 ≤ 2 (r + 1)` terms)
    let S := Finset.univ.filter (fun m : Fin (h + 1) => Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r)
    have hzero : ∀ m : Fin (h + 1), m ∉ S → c1 r j.val m.val = 0 := fun m hm => by
      have hgt : r < Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) := by
        simpa [S] using hm
      exact orthoQHermite_triple_zero_of_lt hl (by omega)
    have hsum_eq : (∑ m : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val|) =
        ∑ m ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val| := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      rw [hzero m hm, abs_zero, mul_zero]
    rw [hsum_eq]
    have hcard : S.card ≤ 2 * (r + 1) := by
      have hsub : S.image (fun m : Fin (h + 1) => m.val) ⊆ Finset.Icc (j.val - r) (j.val + r) := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hd : Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_Icc]; omega
      have h1 : S.card = (S.image fun m : Fin (h + 1) => m.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      rw [h1]
      have h2 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h2; omega
    have hterm : ∀ m ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val| ≤
        qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := fun m hm => by
      have hd : Int.natAbs ((j.val : ℤ) - (m.val : ℤ)) ≤ r := (Finset.mem_filter.mp hm).2
      have hrat : ((j.val : ℝ) + 1) / ((m.val : ℝ) + 1) ≤ (r : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hjle : (j.val : ℝ) ≤ (m.val : ℝ) + (r : ℝ) := by exact_mod_cast (show j.val ≤ m.val + r by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) r]
      have hrats : ((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s ≤ ((r : ℝ) + 1) ^ s := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat s
      have hc : |c1 r j.val m.val| ≤ qHermiteConst lam * ((r : ℝ) + 1) :=
        orthoQHermite_triple_abs_le hl r j.val m.val
      calc _ ≤ ((r : ℝ) + 1) ^ s * (qHermiteConst lam * ((r : ℝ) + 1)) :=
            mul_le_mul hrats hc (abs_nonneg _) (by positivity)
        _ = qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by rw [pow_succ]; ring
    calc ∑ m ∈ S, (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val|
        ≤ ∑ _m ∈ S, qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) := by simp
      _ ≤ (2 * ((r : ℝ) + 1)) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = B r := by dsimp only [B]; rw [pow_succ]; ring
  have h1d_col : ∀ (r : ℕ) (m : Fin (h + 1)),
      ∑ j : Fin (h + 1),
        (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val| ≤ B r := by
    intro r m
    have hsym : ∀ j : Fin (h + 1), c1 r j.val m.val = c1 r m.val j.val := fun j => by
      dsimp only [c1]; congr 1; funext x; ring
    have hbd_each : ∀ j : Fin (h + 1),
        (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val| ≤
          if Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r then
            qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)
          else 0 := fun j => by
      by_cases hd : Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r
      · rw [if_pos hd]
        have hrat : ((j.val : ℝ) + 1) / ((m.val : ℝ) + 1) ≤ (r : ℝ) + 1 := by
          rw [div_le_iff₀ (by positivity)]
          have hjle : (j.val : ℝ) ≤ (m.val : ℝ) + (r : ℝ) := by exact_mod_cast (show j.val ≤ m.val + r by omega)
          nlinarith [Nat.cast_nonneg (α := ℝ) m.val, Nat.cast_nonneg (α := ℝ) r]
        have hrats : ((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s ≤ ((r : ℝ) + 1) ^ s := by
          rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat s
        have hc : |c1 r j.val m.val| ≤ qHermiteConst lam * ((r : ℝ) + 1) :=
          orthoQHermite_triple_abs_le hl r j.val m.val
        calc _ ≤ ((r : ℝ) + 1) ^ s * (qHermiteConst lam * ((r : ℝ) + 1)) :=
              mul_le_mul hrats hc (abs_nonneg _) (by positivity)
          _ = qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by rw [pow_succ]; ring
      · rw [if_neg hd]
        have hz : c1 r j.val m.val = 0 := orthoQHermite_triple_zero_of_lt hl (by omega)
        rw [hz, abs_zero, mul_zero]
    let S := Finset.univ.filter (fun j : Fin (h + 1) => Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r)
    have hcard : S.card ≤ 2 * (r + 1) := by
      have hsub : S.image (fun j : Fin (h + 1) => j.val) ⊆ Finset.Icc (m.val - r) (m.val + r) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hd : Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_Icc]; omega
      have h1 : S.card = (S.image fun j : Fin (h + 1) => j.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      rw [h1]
      have h2 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h2; omega
    calc ∑ j : Fin (h + 1), (((j.val : ℝ) + 1) ^ s / ((m.val : ℝ) + 1) ^ s) * |c1 r j.val m.val|
        ≤ ∑ j : Fin (h + 1), if Int.natAbs ((m.val : ℤ) - (j.val : ℤ)) ≤ r then
            qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) else 0 := Finset.sum_le_sum fun j _ => hbd_each j
      _ = ∑ _j ∈ S, qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1) := by rw [← Finset.sum_filter]
      _ = (S.card : ℝ) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) := by simp
      _ ≤ (2 * ((r : ℝ) + 1)) * (qHermiteConst lam * ((r : ℝ) + 1) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = B r := by dsimp only [B]; rw [pow_succ]; ring
  -- Now apply 4D `schur_test_l2` with kernel `K j m = (stdWeight s j / stdWeight s m) * ∏ i, c1 (k i) (j i) (m i)`!
  let K : HeadIdx4 h → HeadIdx4 h → ℝ := fun j m =>
    (stdWeight s j.val / stdWeight s m.val) * ∏ i : Fin 4, c1 (k i) (j.val i) (m.val i)
  let M_tot : ℝ := ∏ i : Fin 4, B (k i)
  have hM_eq : M_tot = (2 * qHermiteConst lam) ^ 4 * ∏ i : Fin 4, ((k i : ℝ) + 1) ^ (s + 2) := by
    dsimp only [M_tot, B]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM_nn : 0 ≤ M_tot := Finset.prod_nonneg fun i _ => hB_nn (k i)
  have hrow : ∀ j : HeadIdx4 h, ∑ m : HeadIdx4 h, |K j m| ≤ M_tot := fun j => by
    have hprod_eq : ∀ m : HeadIdx4 h, |K j m| =
        ∏ i : Fin 4, (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)| := fun m => by
      dsimp only [K]; unfold stdWeight
      rw [abs_mul, abs_of_pos (div_pos (Finset.prod_pos fun _ _ => by positivity) (Finset.prod_pos fun _ _ => by positivity)),
        Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    have hsum_le : (∑ m : HeadIdx4 h, ∏ i : Fin 4,
          (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)|) ≤
        ∑ m : Fin 4 → Fin (h + 1), ∏ i : Fin 4,
          (((j.val i : ℝ) + 1) ^ s / ((m i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m i)| := by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun m i => ⟨m.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      have hImg : (∑ m : HeadIdx4 h, ∏ i : Fin 4,
            (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)|) =
          ∑ m ∈ Finset.univ.image emb, ∏ i : Fin 4,
            (((j.val i : ℝ) + 1) ^ s / ((m i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m i)| :=
        (Finset.sum_image (f := fun m : Fin 4 → Fin (h + 1) =>
          ∏ i : Fin 4, (((j.val i : ℝ) + 1) ^ s / ((m i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m i)|)
          (fun a _ b _ h => emb.injective h)).symm
      rw [hImg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    refine hsum_le.trans ?_
    rw [← Fintype.prod_sum (fun (i : Fin 4) (mi : Fin (h + 1)) =>
      (((j.val i : ℝ) + 1) ^ s / ((mi.val : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) mi.val|)]
    exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ =>
      h1d_row (k i) ⟨j.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => j.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp j.property))⟩
  have hcol : ∀ m : HeadIdx4 h, ∑ j : HeadIdx4 h, |K j m| ≤ M_tot := fun m => by
    have hprod_eq : ∀ j : HeadIdx4 h, |K j m| =
        ∏ i : Fin 4, (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)| := fun j => by
      dsimp only [K]; unfold stdWeight
      rw [abs_mul, abs_of_pos (div_pos (Finset.prod_pos fun _ _ => by positivity) (Finset.prod_pos fun _ _ => by positivity)),
        Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    have hsum_le : (∑ j : HeadIdx4 h, ∏ i : Fin 4,
          (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)|) ≤
        ∑ j : Fin 4 → Fin (h + 1), ∏ i : Fin 4,
          (((j i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j i) (m.val i)| := by
      let emb : HeadIdx4 h ↪ (Fin 4 → Fin (h + 1)) :=
        ⟨fun j i => ⟨j.val i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun t => j.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp j.property))⟩,
         fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))⟩
      have hImg : (∑ j : HeadIdx4 h, ∏ i : Fin 4,
            (((j.val i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j.val i) (m.val i)|) =
          ∑ j ∈ Finset.univ.image emb, ∏ i : Fin 4,
            (((j i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j i) (m.val i)| :=
        (Finset.sum_image (f := fun j : Fin 4 → Fin (h + 1) =>
          ∏ i : Fin 4, (((j i : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) (j i) (m.val i)|)
          (fun a _ b _ h => emb.injective h)).symm
      rw [hImg]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    refine hsum_le.trans ?_
    rw [← Fintype.prod_sum (fun (i : Fin 4) (ji : Fin (h + 1)) =>
      (((ji.val : ℝ) + 1) ^ s / ((m.val i : ℝ) + 1) ^ s) * |c1 (k i) ji.val (m.val i)|)]
    exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ =>
      h1d_col (k i) ⟨m.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun t => m.val t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩
  let w : HeadIdx4 h → ℂ := fun m => (stdWeight s m.val : ℂ) * u m
  have hnorm_eq : hsNormSq s M4 = l2NormSq4 (fun j => ∑ m : HeadIdx4 h, (K j m : ℂ) * w m) := by
    unfold hsNormSq l2NormSq4
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvec : (stdWeight s j.val : ℂ) * M4 j = ∑ m : HeadIdx4 h, (K j m : ℂ) * w m := by
      dsimp only [M4, K, w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hwm : (stdWeight s m.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (stdWeight_pos s m.val).ne'
      push_cast; field_simp [hwm]
    change stdWeight s j.val ^ 2 * ‖M4 j‖ ^ 2 = ‖∑ m : HeadIdx4 h, (K j m : ℂ) * w m‖ ^ 2
    rw [← hvec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s j.val).le, mul_pow]
  have hw_eq : l2NormSq4 w = hsNormSq s u := by
    unfold l2NormSq4 hsNormSq
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stdWeight_pos s m.val).le, mul_pow]
  have hschur := schur_test_l2 K hM_nn hrow hcol w
  rw [← hnorm_eq, hw_eq] at hschur
  rw [← hM_eq]
  calc hsNorm s M4 ≤ Real.sqrt (M_tot ^ 2 * hsNormSq s u) := Real.sqrt_le_sqrt hschur
    _ = M_tot * hsNorm s u := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]; rfl

/-- Elementary exponential-polynomial ceiling `x ^ k * exp (-α * x) ≤ (k / α) ^ k` for `x ≥ 0, α > 0`
(re-expressed cleanly from `pow_mul_exp_neg_le`). -/
theorem pow_mul_exp_neg_bound {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (k : ℕ) :
    x ^ k * Real.exp (-α * x) ≤ (k.factorial : ℝ) / α ^ k := by
  have h1 := pow_mul_exp_neg_le hx hα k
  simpa [neg_mul] using h1

/-- **Universal Infinite-Mode Positive Poisson-Mehler Spectral Sum (`m ≥ 1`):**
for every `p : ℕ`, there exists `C_p > 0` (independent of `τ, b, θ`) such that for ALL
`τ ≥ 1`, `0 < b`, `θ = τ * b ≤ 1`:
`∑' r : ℕ, ((r : ℝ) + 1)^p * |poissonMehlerEigen τ b r - exp(-τ)| ≤ C_p * θ^{-(p+1)}`
AND
`∑' r : ℕ, ((r : ℝ) + 1)^p * |(poissonMehlerEigen τ b r - exp(-τ)) - exp(-θ * r)| ≤ C_p * θ^{-(p+1)} * τ⁻¹`.
(Subtracting the `m = 0` term `exp(-τ)` makes BOTH series summable over ALL `r : ℕ` with ZERO `h` factor
and ZERO `τ` blowup!) -/
theorem poissonMehler_pos_spectral_tsum_le (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {τ b : ℝ}, 1 ≤ τ → 0 < b → τ * b ≤ 1 →
      Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)|) ∧
      (∑' r : ℕ, ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)|) ≤
        C_p * (τ * b) ^ (-(p + 1 : ℤ)) ∧
      Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p *
          |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-(τ * b) * (r : ℝ))|) ∧
      (∑' r : ℕ, ((r : ℝ) + 1) ^ p *
          |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-(τ * b) * (r : ℝ))|) ≤
        C_p * (τ * b) ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
  let Cp1 : ℝ := 2 ^ (2 * p + 3) * (((p + 1).factorial : ℝ) + 1)
  let Cp2 : ℝ := 2 ^ (2 * (p + 2) + 3) * (((p + 3).factorial : ℝ) + 1)
  have hCp1_pos : 0 < Cp1 := by dsimp only [Cp1]; positivity
  have hCp2_pos : 0 < Cp2 := by dsimp only [Cp2]; positivity
  have hts1 : ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * Real.exp (-α * (k : ℝ))) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-α * (k : ℝ))) ≤ Cp1 * α ^ (-(p + 1 : ℤ)) := fun hα hα1 => by
    obtain ⟨h1, h2⟩ := tsum_poly_mul_exp_neg_le p hα hα1
    refine ⟨h1, h2.trans_eq ?_⟩
    dsimp only [Cp1]
    rw [show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hts2 : ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (p + 2) * Real.exp (-α * (k : ℝ))) ∧
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (p + 2) * Real.exp (-α * (k : ℝ))) ≤ Cp2 * α ^ (-(p + 3 : ℤ)) := fun hα hα1 => by
    obtain ⟨h1, h2⟩ := tsum_poly_mul_exp_neg_le (p + 2) hα hα1
    refine ⟨h1, h2.trans_eq ?_⟩
    dsimp only [Cp2]
    rw [show -(p + 3 : ℤ) = -((p + 3 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow,
      show p + 2 + 1 = p + 3 by omega]
  -- Constants for `τ^{k} exp(-τ/2) ≤ K` on `τ ≥ 1`
  let K_r2 : ℝ := ((p + 3).factorial : ℝ) / (1 / 2 : ℝ) ^ (p + 3)
  let K_r1 : ℝ := ((p + 2).factorial : ℝ) / (1 / 2 : ℝ) ^ (p + 2)
  let K_e8 : ℝ := ((p + 2).factorial : ℝ) / (1 / 8 : ℝ) ^ (p + 2)
  let C_p : ℝ := 2 * (Cp1 * 2 ^ (p + 1) + Cp1 * K_r2 + 2 ^ (p + 3) * K_r1 + 8 * Cp2 * 2 ^ (p + 3) + 4 * 2 ^ (p + 1) * K_e8 + 1)
  refine ⟨C_p, by dsimp only [C_p, K_r2, K_r1, K_e8]; positivity, fun {τ b} hτ1 hb0 hθ1 => ?_⟩
  let θ : ℝ := τ * b
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hθ0 : 0 < θ := mul_pos hτ0 hb0
  have hb1 : b ≤ 1 := by nlinarith
  have hθ2_pos : 0 < θ / 2 := by positivity
  have hθ2_le1 : θ / 2 ≤ 1 := by linarith
  have hsum_θ2 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) :=
    (hts1 hθ2_pos hθ2_le1).1
  have hts_θ2 : (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) ≤
      Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) := by
    have h1 := (hts1 hθ2_pos hθ2_le1).2
    refine h1.trans_eq ?_
    rw [show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring, div_zpow, _root_.zpow_neg, _root_.zpow_neg,
      zpow_natCast, zpow_natCast, div_inv_eq_mul]
    ring
  have hsum_b : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) :=
    (hts1 hb0 hb1).1
  have hts_b : (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) ≤
      Cp1 * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) := by
    have h1 := (hts1 hb0 hb1).2
    refine h1.trans_eq ?_
    have hb_eq : b = θ / τ := by dsimp only [θ]; field_simp [hτ0.ne']
    rw [hb_eq, show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring, div_zpow, _root_.zpow_neg, _root_.zpow_neg,
      zpow_natCast, zpow_natCast, div_inv_eq_mul]
    ring
  -- Pointwise nonnegativity: `poissonMehlerEigen τ b r ≥ exp(-τ)`
  have hpm_ge : ∀ r : ℕ, Real.exp (-τ) ≤ poissonMehlerEigen τ b r := fun r => by
    rw [poisson_mehler_eigen_identity]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ τ * Real.exp (-b * (r : ℝ)) := by positivity
    linarith
  -- Regime 1 (`b * r ≤ 1`): `poissonMehlerEigen τ b r ≤ exp(-(θ / 2) * r)` and `exp(-τ) ≤ exp(-(θ / 2) * r)`
  have hreg1_pm : ∀ r : ℕ, b * (r : ℝ) ≤ 1 →
      poissonMehlerEigen τ b r ≤ Real.exp (-(θ / 2) * (r : ℝ)) := fun r hbr => by
    rw [poisson_mehler_eigen_identity]
    apply Real.exp_le_exp.mpr
    -- `1 - exp(-x) ≥ x / 2` for `0 ≤ x ≤ 1` (since `exp(-x) ≤ 1 - x + x²/2 ≤ 1 - x/2` for `x ∈ [0,1]`)
    have hx0 : 0 ≤ b * (r : ℝ) := by positivity
    have hexp_le : Real.exp (-(b * (r : ℝ))) ≤ 1 - (b * (r : ℝ)) / 2 := by
      have h1 : 1 + b * (r : ℝ) + (b * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (b * (r : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg hx0 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, div_one] at h
        linarith
      have h2 : 1 ≤ (1 - (b * (r : ℝ)) / 2) * Real.exp (b * (r : ℝ)) := by
        have hpos : 0 ≤ 1 - (b * (r : ℝ)) / 2 := by linarith
        have h3 : (1 - (b * (r : ℝ)) / 2) * (1 + b * (r : ℝ) + (b * (r : ℝ)) ^ 2 / 2) ≤
            (1 - (b * (r : ℝ)) / 2) * Real.exp (b * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hpos
        have hpoly : 1 ≤ (1 - (b * (r : ℝ)) / 2) * (1 + b * (r : ℝ) + (b * (r : ℝ)) ^ 2 / 2) := by
          have : (1 - (b * (r : ℝ)) / 2) * (1 + b * (r : ℝ) + (b * (r : ℝ)) ^ 2 / 2) - 1 =
              (b * (r : ℝ)) / 2 * (1 - (b * (r : ℝ)) ^ 2 / 2) := by ring
          have : (b * (r : ℝ)) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        linarith
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hmul : τ * (Real.exp (-b * (r : ℝ)) - 1) ≤ -(θ / 2) * (r : ℝ) := by
      have hneg : -b * (r : ℝ) = -(b * (r : ℝ)) := by ring
      rw [hneg]
      dsimp only [θ]; nlinarith
    exact hmul
  -- Regime 2 (`1 < b * r`): `0 ≤ poissonMehlerEigen τ b r - exp(-τ) ≤ τ * exp(-τ / 2) * exp(-b * r)`
  have hreg2_pm : ∀ r : ℕ, 1 < b * (r : ℝ) →
      poissonMehlerEigen τ b r - Real.exp (-τ) ≤ τ * Real.exp (-(1 / 2 : ℝ) * τ) * Real.exp (-b * (r : ℝ)) := fun r hbr => by
    rw [poisson_mehler_eigen_identity]
    have hrew : Real.exp (τ * (Real.exp (-b * (r : ℝ)) - 1)) - Real.exp (-τ) =
        Real.exp (-τ) * (Real.exp (τ * Real.exp (-b * (r : ℝ))) - 1) := by
      rw [show τ * (Real.exp (-b * (r : ℝ)) - 1) = -τ + τ * Real.exp (-b * (r : ℝ)) by ring, Real.exp_add]
      ring
    rw [hrew]
    let u := τ * Real.exp (-b * (r : ℝ))
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have he_lt : Real.exp (-b * (r : ℝ)) ≤ 1 / 2 := by
      have h1 : Real.exp (b * (r : ℝ)) ≥ 2 := by
        have := Real.add_one_le_exp (b * (r : ℝ)); linarith
      rw [show -b * (r : ℝ) = -(b * (r : ℝ)) by ring, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hu_le : u ≤ τ / 2 := by dsimp only [u]; nlinarith
    -- `exp(u) - 1 ≤ u * exp(u)` for `u ≥ 0` (from `1 - u ≤ exp(-u)`)
    have hexp_sub : Real.exp u - 1 ≤ u * Real.exp u := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    calc Real.exp (-τ) * (Real.exp u - 1)
        ≤ Real.exp (-τ) * (u * Real.exp u) := mul_le_mul_of_nonneg_left hexp_sub (Real.exp_pos _).le
      _ ≤ Real.exp (-τ) * (u * Real.exp (τ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) hu0) (Real.exp_pos _).le
      _ = (Real.exp (-τ) * Real.exp (τ / 2)) * u := by ring
      _ = τ * Real.exp (-(1 / 2 : ℝ) * τ) * Real.exp (-b * (r : ℝ)) := by
          rw [← Real.exp_add]; dsimp only [u]; ring_nf
  -- Part 1: Summability & bound for `∑' (r+1)^p |poissonMehlerEigen τ b r - exp(-τ)|`
  have hmaj1 : ∀ r : ℕ, ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)| ≤
      ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ)) +
      (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) := fun r => by
    rw [abs_of_nonneg (sub_nonneg.mpr (hpm_ge r))]
    by_cases hbr : b * (r : ℝ) ≤ 1
    · have h1 : poissonMehlerEigen τ b r - Real.exp (-τ) ≤ Real.exp (-(θ / 2) * (r : ℝ)) := by
        linarith [hreg1_pm r hbr, Real.exp_pos (-τ)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ p)
      have hnn : 0 ≤ (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) := by positivity
      linarith
    · push_neg at hbr
      have h1 := mul_le_mul_of_nonneg_left (hreg2_pm r hbr) (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ p)
      have hnn : 0 ≤ ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ)) := by positivity
      linarith
  have hsum_maj1 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ)) +
      (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ)))) :=
    hsum_θ2.add (hsum_b.mul_left _)
  have hsum1 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)|) :=
    hsum_maj1.of_nonneg_of_le (fun _ => by positivity) hmaj1
  have hτ_kill : τ ^ (p + 3) * Real.exp (-(1 / 2 : ℝ) * τ) ≤ K_r2 :=
    pow_mul_exp_neg_bound hτ0.le (by norm_num) (p + 3)
  have hτ_kill_p2 : τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ) ≤ K_r2 * τ⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hτ_kill (inv_nonneg.mpr hτ0.le)
    have hp3 : τ ^ (p + 3) = τ ^ (p + 2) * τ := by
      rw [show p + 3 = (p + 2) + 1 by omega, pow_succ]
    have heq : τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ) =
        (τ ^ (p + 3) * Real.exp (-(1 / 2 : ℝ) * τ)) * τ⁻¹ := by
      rw [hp3]; field_simp [hτ0.ne']
    rw [heq]; exact hmul
  have hbound1 : (∑' r : ℕ, ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)|) ≤
      (Cp1 * 2 ^ (p + 1) + Cp1 * K_r2 * τ⁻¹) * θ ^ (-(p + 1 : ℤ)) := by
    calc _ ≤ ∑' r : ℕ, (((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ)) +
              (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ)))) :=
            Summable.tsum_le_tsum hmaj1 hsum1 hsum_maj1
      _ = (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) +
          (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) := by
            rw [hsum_θ2.tsum_add (hsum_b.mul_left _), tsum_mul_left]
      _ ≤ Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) +
          (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (Cp1 * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ))) :=
            add_le_add hts_θ2 (mul_le_mul_of_nonneg_left hts_b (by positivity))
      _ = Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) +
          Cp1 * (τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ)) * θ ^ (-(p + 1 : ℤ)) := by
            rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]; ring
      _ ≤ Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) + Cp1 * (K_r2 * τ⁻¹) * θ ^ (-(p + 1 : ℤ)) := by
            have hθp_nn : 0 ≤ θ ^ (-(p + 1 : ℤ)) := zpow_nonneg hθ0.le _
            gcongr
      _ = (Cp1 * 2 ^ (p + 1) + Cp1 * K_r2 * τ⁻¹) * θ ^ (-(p + 1 : ℤ)) := by ring
  have hinv_le1 : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ1
  have hbound1' : (∑' r : ℕ, ((r : ℝ) + 1) ^ p * |poissonMehlerEigen τ b r - Real.exp (-τ)|) ≤
      C_p * θ ^ (-(p + 1 : ℤ)) := by
    refine hbound1.trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hθ0.le _))
    have hK_nn : 0 ≤ Cp1 * K_r2 := by dsimp only [K_r2]; positivity
    have h1 : Cp1 * K_r2 * τ⁻¹ ≤ Cp1 * K_r2 := mul_le_of_le_one_right hK_nn hinv_le1
    have hA : 0 ≤ Cp1 * 2 ^ (p + 1) := by positivity
    have hB : 0 ≤ 2 ^ (p + 3) * K_r1 := by dsimp only [K_r1]; positivity
    have hC : 0 ≤ 8 * Cp2 * 2 ^ (p + 3) := by positivity
    have hD : 0 ≤ 4 * 2 ^ (p + 1) * K_e8 := by dsimp only [K_e8]; positivity
    dsimp only [C_p]
    linarith
  -- Part 2: Difference `(poissonMehlerEigen τ b r - exp(-τ)) - exp(-θ * r)`
  have hsum_θ2_p2 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) :=
    (hts2 hθ2_pos hθ2_le1).1
  have hts_θ2_p2 : (∑' r : ℕ, ((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) ≤
      Cp2 * 2 ^ (p + 3) * θ ^ (-(p + 3 : ℤ)) := by
    have h1 := (hts2 hθ2_pos hθ2_le1).2
    refine h1.trans_eq ?_
    rw [show -(p + 3 : ℤ) = -((p + 3 : ℕ) : ℤ) by push_cast; ring, div_zpow, _root_.zpow_neg, _root_.zpow_neg,
      zpow_natCast, zpow_natCast, div_inv_eq_mul]
    ring
  have hreg1_diff : ∀ r : ℕ, b * (r : ℝ) ≤ 1 →
      |poissonMehlerEigen τ b r - Real.exp (-θ * (r : ℝ))| ≤
        (θ ^ 2 / τ) * ((r : ℝ) + 1) ^ 2 * Real.exp (-(θ / 2) * (r : ℝ)) := fun r hbr => by
    rw [poisson_mehler_eigen_identity]
    let x := b * (r : ℝ)
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hexp_lo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hexp_hi : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have h1 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
        have h := Real.sum_le_exp_of_nonneg hx0 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
        linarith
      have hpos : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hpos
      have hpoly : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
        have : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 1 =
            x ^ 3 / 6 * (1 - x) + x ^ 4 / 12 * (3 + x) := by ring
        have h1mx : 0 ≤ 1 - x := by linarith
        nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4]
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos x)).mpr (by linarith)
    have hA_ge : -θ * (r : ℝ) ≤ τ * (Real.exp (-b * (r : ℝ)) - 1) := by
      have : -b * (r : ℝ) = -x := by dsimp only [x]; ring
      rw [this]; dsimp only [θ, x]; nlinarith
    have hA_le : τ * (Real.exp (-b * (r : ℝ)) - 1) ≤ -(θ / 2) * (r : ℝ) := by
      have h1 := hreg1_pm r hbr
      rw [poisson_mehler_eigen_identity] at h1
      exact Real.exp_le_exp.mp h1
    have hgap : τ * (Real.exp (-b * (r : ℝ)) - 1) - (-θ * (r : ℝ)) ≤ θ ^ 2 * (r : ℝ) ^ 2 / (2 * τ) := by
      have : -b * (r : ℝ) = -x := by dsimp only [x]; ring
      rw [this]
      have hsub : τ * (Real.exp (-x) - 1) - (-θ * (r : ℝ)) = τ * (Real.exp (-x) - (1 - x)) := by
        dsimp only [θ, x]; ring
      rw [hsub]
      have h1 : τ * (Real.exp (-x) - (1 - x)) ≤ τ * (x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ0.le
      refine h1.trans_eq ?_
      dsimp only [θ, x]; field_simp [hτ0.ne']
    have hexp_mvt : Real.exp (τ * (Real.exp (-b * (r : ℝ)) - 1)) - Real.exp (-θ * (r : ℝ)) ≤
        (τ * (Real.exp (-b * (r : ℝ)) - 1) - (-θ * (r : ℝ))) * Real.exp (τ * (Real.exp (-b * (r : ℝ)) - 1)) := by
      set v := τ * (Real.exp (-b * (r : ℝ)) - 1)
      set u := -θ * (r : ℝ)
      have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos v).le
      rw [sub_mul, one_mul, ← Real.exp_add, show -(v - u) + v = u by ring] at h2
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hA_ge))]
    have hr_le : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    calc _ ≤ (θ ^ 2 * (r : ℝ) ^ 2 / (2 * τ)) * Real.exp (-(θ / 2) * (r : ℝ)) :=
          hexp_mvt.trans (mul_le_mul hgap (Real.exp_le_exp.mpr hA_le) (Real.exp_pos _).le (by positivity))
      _ ≤ (θ ^ 2 / τ) * ((r : ℝ) + 1) ^ 2 * Real.exp (-(θ / 2) * (r : ℝ)) := by
          have h1 : θ ^ 2 * (r : ℝ) ^ 2 / (2 * τ) ≤ (θ ^ 2 / τ) * ((r : ℝ) + 1) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have h2 : (θ ^ 2 / τ) * ((r : ℝ) + 1) ^ 2 * (2 * τ) = 2 * θ ^ 2 * ((r : ℝ) + 1) ^ 2 := by
              field_simp [hτ0.ne']
            rw [h2]; nlinarith [sq_nonneg θ]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- Bound the indicator sum `∑_{b r ≤ 1} (r+1)^p * exp(-τ)`
  let N_cut : ℕ := Nat.floor (b⁻¹) + 1
  have hreg1_cut : ∀ r : ℕ, b * (r : ℝ) ≤ 1 → r < N_cut := fun r hbr => by
    have hr_le : (r : ℝ) ≤ b⁻¹ := (le_inv_mul_iff₀ hb0).mpr (by linarith) |>.trans_eq (mul_one _)
    have hfl : r ≤ Nat.floor (b⁻¹) := Nat.le_floor hr_le
    dsimp only [N_cut]; omega
  -- Pointwise majorant for Part 2!
  let M2 (r : ℕ) : ℝ :=
    (θ ^ 2 / τ) * (((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) +
    (if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0) +
    (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) +
    Real.exp (-(1 / 2 : ℝ) * τ) * (((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ)))
  have hmaj2 : ∀ r : ℕ, ((r : ℝ) + 1) ^ p *
        |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ))| ≤ M2 r := fun r => by
    dsimp only [M2]
    by_cases hbr : b * (r : ℝ) ≤ 1
    · have hrlt : r < N_cut := hreg1_cut r hbr
      rw [if_pos hrlt]
      have htri : |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ))| ≤
          |poissonMehlerEigen τ b r - Real.exp (-θ * (r : ℝ))| + Real.exp (-τ) := by
        have : (poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ)) =
            (poissonMehlerEigen τ b r - Real.exp (-θ * (r : ℝ))) - Real.exp (-τ) := by ring
        rw [this]; exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (Real.exp_pos _)])
      have h1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add (hreg1_diff r hbr) le_rfl))
        (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ p)
      have hpow : ((r : ℝ) + 1) ^ p * ((θ ^ 2 / τ) * ((r : ℝ) + 1) ^ 2 * Real.exp (-(θ / 2) * (r : ℝ))) =
          (θ ^ 2 / τ) * (((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) := by
        rw [pow_add]; ring
      have hnn3 : 0 ≤ (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) := by positivity
      have hnn4 : 0 ≤ Real.exp (-(1 / 2 : ℝ) * τ) * (((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) := by positivity
      rw [mul_add, hpow] at h1
      linarith
    · push_neg at hbr
      have htri : |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ))| ≤
          (poissonMehlerEigen τ b r - Real.exp (-τ)) + Real.exp (-θ * (r : ℝ)) := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (hpm_ge r)), abs_of_pos (Real.exp_pos _)]
      have hexp_split : Real.exp (-θ * (r : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * τ) * Real.exp (-(θ / 2) * (r : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hθr : τ < θ * (r : ℝ) := by
          calc τ = τ * 1 := (mul_one τ).symm
            _ < τ * (b * (r : ℝ)) := mul_lt_mul_of_pos_left hbr hτ0
            _ = θ * (r : ℝ) := by dsimp only [θ]; ring
        linarith
      have h1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add (hreg2_pm r hbr) hexp_split))
        (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ p)
      have hnn1 : 0 ≤ (θ ^ 2 / τ) * (((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) := by positivity
      have hnn2 : 0 ≤ if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0 := by
        split_ifs <;> positivity
      rw [mul_add] at h1
      linarith
  have hsum_cut : Summable (fun r : ℕ => if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N_cut) fun r hr => by
      have : ¬ r < N_cut := by simpa using hr
      rw [if_neg this]
  have hsum_maj2 : Summable M2 :=
    (((hsum_θ2_p2.mul_left _).add hsum_cut).add (hsum_b.mul_left _)).add (hsum_θ2.mul_left _)
  have hsum2 : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ p *
        |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ))|) :=
    hsum_maj2.of_nonneg_of_le (fun _ => by positivity) hmaj2
  have hts_cut : (∑' r : ℕ, if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0) ≤
      2 ^ (p + 3) * K_r1 * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
    rw [tsum_eq_sum (s := Finset.range N_cut) (fun r hr => by
      have : ¬ r < N_cut := by simpa using hr
      rw [if_neg this])]
    have hN_le : (N_cut : ℝ) ≤ 2 * (τ / θ) := by
      have h1 : (Nat.floor (b⁻¹) : ℝ) ≤ b⁻¹ := Nat.floor_le (by positivity)
      have h2 : (1 : ℝ) ≤ b⁻¹ := one_le_inv₀ hb0 |>.mpr hb1
      have hb_inv : b⁻¹ = τ / θ := by dsimp only [θ]; field_simp [hτ0.ne', hb0.ne']
      dsimp only [N_cut]; push_cast; linarith
    have hsum_f : (∑ r ∈ Finset.range N_cut, if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0) ≤
        (N_cut : ℝ) * ((N_cut : ℝ) ^ p * Real.exp (-τ)) := by
      calc _ = ∑ r ∈ Finset.range N_cut, ((r : ℝ) + 1) ^ p * Real.exp (-τ) :=
            Finset.sum_congr rfl fun r hr => if_pos (Finset.mem_range.mp hr)
        _ ≤ ∑ _r ∈ Finset.range N_cut, ((N_cut : ℝ) ^ p * Real.exp (-τ)) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)) p)
              (Real.exp_pos _).le
        _ = (N_cut : ℝ) * ((N_cut : ℝ) ^ p * Real.exp (-τ)) := by simp
    have hN_pow : (N_cut : ℝ) ^ (p + 1) ≤ 2 ^ (p + 1) * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) := by
      calc (N_cut : ℝ) ^ (p + 1) ≤ (2 * (τ / θ)) ^ (p + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le (p + 1)
        _ = 2 ^ (p + 1) * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) := by
            rw [mul_pow, div_pow, show -(p + 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring,
              _root_.zpow_neg, zpow_natCast]
            ring
    have hexp_half : Real.exp (-τ) ≤ Real.exp (-(1 / 2 : ℝ) * τ) := Real.exp_le_exp.mpr (by linarith)
    have hτ_k1 : τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ) ≤ K_r1 :=
      pow_mul_exp_neg_bound hτ0.le (by norm_num) (p + 2)
    calc _ ≤ (N_cut : ℝ) ^ (p + 1) * Real.exp (-τ) := by
          refine hsum_f.trans_eq ?_; rw [pow_succ]; ring
      _ ≤ (2 ^ (p + 1) * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ))) * Real.exp (-(1 / 2 : ℝ) * τ) :=
          mul_le_mul hN_pow hexp_half (Real.exp_pos _).le (by positivity)
      _ = 2 ^ (p + 1) * (τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ)) * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
          rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]; field_simp [hτ0.ne']; ring
      _ ≤ 2 ^ (p + 1) * K_r1 * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
          have hθp_nn : 0 ≤ θ ^ (-(p + 1 : ℤ)) := zpow_nonneg hθ0.le _
          gcongr
      _ ≤ 2 ^ (p + 3) * K_r1 * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
          have h2le : (2 : ℝ) ^ (p + 1) ≤ 2 ^ (p + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hθp_nn : 0 ≤ θ ^ (-(p + 1 : ℤ)) := zpow_nonneg hθ0.le _
          have hK_nn : 0 ≤ K_r1 := by dsimp only [K_r1]; positivity
          gcongr
  have hbound2 : (∑' r : ℕ, ((r : ℝ) + 1) ^ p *
        |(poissonMehlerEigen τ b r - Real.exp (-τ)) - Real.exp (-θ * (r : ℝ))|) ≤
      C_p * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
    have hts_M2 : (∑' r : ℕ, M2 r) =
        (θ ^ 2 / τ) * (∑' r : ℕ, ((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) +
        (∑' r : ℕ, if r < N_cut then ((r : ℝ) + 1) ^ p * Real.exp (-τ) else 0) +
        (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) +
        Real.exp (-(1 / 2 : ℝ) * τ) * (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) := by
      dsimp only [M2]
      rw [(((hsum_θ2_p2.mul_left _).add hsum_cut).add (hsum_b.mul_left _)).tsum_add (hsum_θ2.mul_left _),
        ((hsum_θ2_p2.mul_left _).add hsum_cut).tsum_add (hsum_b.mul_left _),
        (hsum_θ2_p2.mul_left _).tsum_add hsum_cut]
      simp only [tsum_mul_left]
    have hT1 : (θ ^ 2 / τ) * (∑' r : ℕ, ((r : ℝ) + 1) ^ (p + 2) * Real.exp (-(θ / 2) * (r : ℝ))) ≤
        Cp2 * 2 ^ (p + 3) * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hts_θ2_p2 (by positivity)).trans_eq ?_
      have hzp : θ ^ (2 : ℤ) * θ ^ (-(p + 3 : ℤ)) = θ ^ (-(p + 1 : ℤ)) := by
        rw [← zpow_add₀ hθ0.ne', show (2 : ℤ) + -(p + 3 : ℤ) = -(p + 1 : ℤ) by omega]
      have hzp' : θ ^ 2 * θ ^ (-(p + 3 : ℤ)) = θ ^ (-(p + 1 : ℤ)) := by
        simpa [zpow_ofNat] using hzp
      rw [div_eq_mul_inv]
      linear_combination (Cp2 * 2 ^ (p + 3) * τ⁻¹) * hzp'
    have hT3 : (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-b * (r : ℝ))) ≤
        Cp1 * K_r2 * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
      calc _ ≤ (τ * Real.exp (-(1 / 2 : ℝ) * τ)) * (Cp1 * τ ^ (p + 1) * θ ^ (-(p + 1 : ℤ))) :=
            mul_le_mul_of_nonneg_left hts_b (by positivity)
        _ = Cp1 * (τ ^ (p + 2) * Real.exp (-(1 / 2 : ℝ) * τ)) * θ ^ (-(p + 1 : ℤ)) := by
            rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]; ring
        _ ≤ Cp1 * (K_r2 * τ⁻¹) * θ ^ (-(p + 1 : ℤ)) := by
            have hθp_nn : 0 ≤ θ ^ (-(p + 1 : ℤ)) := zpow_nonneg hθ0.le _
            gcongr
        _ = Cp1 * K_r2 * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by ring
    have hT4 : Real.exp (-(1 / 2 : ℝ) * τ) * (∑' r : ℕ, ((r : ℝ) + 1) ^ p * Real.exp (-(θ / 2) * (r : ℝ))) ≤
        2 * Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
      have hexp_τ : Real.exp (-(1 / 2 : ℝ) * τ) ≤ 2 * τ⁻¹ := by
        have h1 := pow_mul_exp_neg_bound hτ0.le (by norm_num : (0 : ℝ) < 1 / 2) 1
        simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_div_one_div] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hτ0.le)
        refine le_trans ?_ h2
        field_simp [hτ0.ne']; exact le_rfl
      calc _ ≤ (2 * τ⁻¹) * (Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ))) :=
            mul_le_mul hexp_τ hts_θ2 (tsum_nonneg fun _ => by positivity) (by positivity)
        _ = 2 * Cp1 * 2 ^ (p + 1) * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by ring
    calc _ ≤ ∑' r : ℕ, M2 r := Summable.tsum_le_tsum hmaj2 hsum2 hsum_maj2
      _ ≤ (Cp2 * 2 ^ (p + 3) + 2 ^ (p + 3) * K_r1 + Cp1 * K_r2 + 2 * Cp1 * 2 ^ (p + 1)) *
            θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
          rw [hts_M2]; linarith [hT1, hts_cut, hT3, hT4]
      _ ≤ C_p * θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := by
          have hfac : 0 ≤ θ ^ (-(p + 1 : ℤ)) * τ⁻¹ := mul_nonneg (zpow_nonneg hθ0.le _) (inv_nonneg.mpr hτ0.le)
          rw [mul_assoc _ (θ ^ (-(p + 1 : ℤ))) τ⁻¹, mul_assoc C_p (θ ^ (-(p + 1 : ℤ))) τ⁻¹]
          refine mul_le_mul_of_nonneg_right ?_ hfac
          have hA : 0 ≤ Cp1 * 2 ^ (p + 1) := by positivity
          have hB : 0 ≤ Cp1 * K_r2 := by dsimp only [K_r2]; positivity
          have hC : 0 ≤ 2 ^ (p + 3) * K_r1 := by dsimp only [K_r1]; positivity
          have hD : 0 ≤ Cp2 * 2 ^ (p + 3) := by positivity
          have hE : 0 ≤ 4 * 2 ^ (p + 1) * K_e8 := by dsimp only [K_e8]; positivity
          dsimp only [C_p]
          linarith
  exact ⟨hsum1, hbound1', hsum2, hbound2⟩

end HsBanachAndSpectralSums

/-! ### Section 2: Exact Joint-Cell Marginals & `wtD → wtPM_pos → P_θ` Spectral Transport -/

section JointCellMarginalsAndTransport

/-- Helper: `mehlerKernel` positivity on `[-a, a] × [-a, a]`. -/
theorem mehlerKernel_pos_Icc {lam r x y : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    0 < mehlerKernel lam r x y := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  exact mehlerKernel_pos hl hr₀ hr₁
    (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hx)
    (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hy)

/-- Helper: continuity on `[-a, a]` of `x ↦ ∫ y in S, mehlerKernel lam r x y * g y ∂qLaw`
for any measurable subset `S ⊆ [-a, a]` and continuous `g` on `[-a, a]`. -/
theorem mehlerKernel_mul_setIntegral_continuousOn {lam r : ℝ} (hl : 0 < lam)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    ContinuousOn (fun x => ∫ y in S, mehlerKernel lam r x y * g y ∂(qLaw hl : Measure ℝ))
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let μ : Measure ℝ := qLaw hl
  have hcont : ContinuousOn (fun p : ℝ × ℝ => mehlerKernel lam r p.1 p.2 * g p.2) (I ×ˢ I) :=
    (mehlerKernel_continuousOn hl hr₀ hr₁).mul (hg.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  intro x₀ hx₀
  refine continuousWithinAt_of_dominated (μ := μ.restrict S) (bound := fun _ : ℝ => max M 0) ?_ ?_ (integrable_const _) ?_
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    exact (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hx, hSsub hy⟩).aestronglyMeasurable hSm
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    exact ae_restrict_of_forall_mem hSm fun y hy => (hM (x, y) ⟨hx, hSsub hy⟩).trans (le_max_left _ _)
  · exact ae_restrict_of_forall_mem hSm fun y hy =>
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hSsub hy⟩) x₀ hx₀

/-- Exact old-cell marginal of `Joint.size (FibreOf sl (α, a)) / D`:
summing over all fine cells `a : Fin J` gives `J₀⁻¹` identically whenever `J₀ ∣ D` and `J ∣ D`. -/
theorem sum_new_fibreSize_div_D_eq_inv_J0 {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (α : Fin J₀) :
    ∑ a : Fin J, Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) / (D : ℝ) = (J₀ : ℝ)⁻¹ := by
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  rw [← Finset.sum_div]
  have hcard : (∑ a : Fin J, Fintype.card (FibreOf sl (α, a))) = D / J₀ := by
    have hbij : (∑ a : Fin J, Fintype.card (FibreOf sl (α, a))) =
        (Finset.univ.filter (fun p : Fin D => (sl p).1 = α)).card := by
      have h1 : ∀ a : Fin J, Fintype.card (FibreOf sl (α, a)) =
          (Finset.univ.filter (fun p : Fin D => sl p = (α, a))).card := fun a => by
        rw [Fintype.card_subtype]
      simp_rw [h1]
      rw [← Finset.card_biUnion (fun a _ b _ hab =>
        Finset.disjoint_filter.mpr fun p _ ha hb => hab (congrArg Prod.snd (ha.symm.trans hb)))]
      congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨a, ha⟩; exact congrArg Prod.fst ha
      · intro hp; exact ⟨(sl p).2, Prod.ext hp rfl⟩
    rw [hbij]
    have hcond : 0 < D ∧ J₀ ∣ D ∧ J ∣ D := ⟨hD, hJ₀D, hJD⟩
    have hfilt : Finset.univ.filter (fun p : Fin D => (sl p).1 = α) =
        (oldCellSet D J₀ α).map perm.toEmbedding := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding,
        oldCellSet, sl, jointSlot, dif_pos hcond]
      constructor
      · intro hp
        exact ⟨perm.symm p, congrArg Fin.val hp, perm.apply_symm_apply p⟩
      · rintro ⟨q, hq, rfl⟩
        exact Fin.ext (by simpa using hq)
    rw [hfilt, Finset.card_map, card_oldCellSet hD hJ₀ hJ₀D α]
  have hsum : (∑ a : Fin J, Joint.size (FibreOf sl (α, a))) = ((D / J₀ : ℕ) : ℝ) := by
    unfold Joint.size; exact_mod_cast hcard
  rw [hsum, Nat.cast_div hJ₀D (Nat.cast_ne_zero.mpr hJ₀.ne')]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDr]

/-- Exact new-cell marginal of `Joint.size (FibreOf sl (α, a)) / D`:
summing over all coarse cells `α : Fin J₀` gives `J⁻¹` identically whenever `J₀ ∣ D` and `J ∣ D`. -/
theorem sum_old_fibreSize_div_D_eq_inv_J {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (a : Fin J) :
    ∑ α : Fin J₀, Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) / (D : ℝ) = (J : ℝ)⁻¹ := by
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  rw [← Finset.sum_div]
  have hcard : (∑ α : Fin J₀, Fintype.card (FibreOf sl (α, a))) = D / J := by
    have hbij : (∑ α : Fin J₀, Fintype.card (FibreOf sl (α, a))) =
        (Finset.univ.filter (fun p : Fin D => (sl p).2 = a)).card := by
      have h1 : ∀ α : Fin J₀, Fintype.card (FibreOf sl (α, a)) =
          (Finset.univ.filter (fun p : Fin D => sl p = (α, a))).card := fun α => by
        rw [Fintype.card_subtype]
      simp_rw [h1]
      rw [← Finset.card_biUnion (fun α _ β _ hαβ =>
        Finset.disjoint_filter.mpr fun p _ ha hb => hαβ (congrArg Prod.fst (ha.symm.trans hb)))]
      congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨α, hα⟩; exact congrArg Prod.snd hα
      · intro hp; exact ⟨(sl p).1, Prod.ext rfl hp⟩
    rw [hbij]
    have hcond : 0 < D ∧ J₀ ∣ D ∧ J ∣ D := ⟨hD, hJ₀D, hJD⟩
    have hfilt : Finset.univ.filter (fun p : Fin D => (sl p).2 = a) = newCellSet D J a := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, newCellSet, sl, jointSlot,
        dif_pos hcond, Fin.ext_iff]
    rw [hfilt, card_newCellSet hD hJ hJD a]
  have hsum : (∑ α : Fin J₀, Joint.size (FibreOf sl (α, a))) = ((D / J : ℕ) : ℝ) := by
    unfold Joint.size; exact_mod_cast hcard
  rw [hsum, Nat.cast_div hJD (Nat.cast_ne_zero.mpr hJ.ne')]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDr]

/-- Exact row and column sums of `tagSemigroup (physicalSwapRates lam b D) τ` equal `1`. -/
theorem physical_tagSemigroup_row_and_col_sum {lam b τ : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) :
    (∀ p : Fin D, ∑ q : Fin D, tagSemigroup (physicalSwapRates lam b D) τ p q = 1) ∧
    (∀ q : Fin D, ∑ p : Fin D, tagSemigroup (physicalSwapRates lam b D) τ p q = 1) := by
  let P : Matrix (Fin D) (Fin D) ℝ := Matrix.of (physicalSwapRates lam b D)
  have hstoch : ∀ n : ℕ, (∀ p q, 0 ≤ (P ^ n) p q) ∧ (∀ p, ∑ q, (P ^ n) p q = 1) := by
    intro n; induction n with
    | zero =>
      refine ⟨fun p q => by by_cases h : p = q <;> simp [h], fun p => by simp [Matrix.one_apply]⟩
    | succ n ih =>
      refine ⟨fun p q => ?_, fun p => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 p k) (physicalSwapRates_nonneg lam b D k q)
      · rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
        have h1 : ∀ k, ∑ q : Fin D, (P ^ n) p k * P k q = (P ^ n) p k := fun k => by
          rw [← Finset.mul_sum, show ∑ q : Fin D, P k q = 1 from physicalSwapRates_row_sum hl hb hD k, mul_one]
        simp_rw [h1]; exact ih.2 p
  have hsym : ∀ p q : Fin D, tagSemigroup (physicalSwapRates lam b D) τ p q =
      tagSemigroup (physicalSwapRates lam b D) τ q p := by
    have hPsym : P.transpose = P := by ext i j; exact physicalSwapRates_symm lam b D j i
    have hPpow : ∀ n : ℕ, (P ^ n).transpose = P ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.transpose_mul, hPsym, ih, ← pow_succ', pow_succ]
    intro p q
    rw [physical_tagSemigroup_eq_poisson_pow hl hb hD p q, physical_tagSemigroup_eq_poisson_pow hl hb hD q p]
    refine tsum_congr fun n => ?_
    have h1 := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ => M p q) (hPpow n)
    exact congrArg (poissonWeight τ n * ·) h1.symm
  have hrow : ∀ p : Fin D, ∑ q : Fin D, tagSemigroup (physicalSwapRates lam b D) τ p q = 1 := fun p => by
    simp_rw [physical_tagSemigroup_eq_poisson_pow hl hb hD p]
    have hsum : ∀ q : Fin D, Summable (fun n : ℕ => poissonWeight τ n * (P ^ n) p q) := fun q => by
      refine Summable.of_norm_bounded (g := fun n => |poissonWeight τ n|)
        ((poissonWeight_summable τ).abs) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hstoch n).1 p q)]
      have hle1 : (P ^ n) p q ≤ 1 := by
        have h := Finset.single_le_sum (fun r _ => (hstoch n).1 p r) (Finset.mem_univ q)
        linarith [(hstoch n).2 p]
      exact mul_le_of_le_one_right (abs_nonneg _) hle1
    rw [← Summable.tsum_finsetSum (fun q _ => hsum q)]
    simp_rw [← Finset.mul_sum, (hstoch _).2 p, mul_one]
    exact poissonWeight_tsum τ
  exact ⟨hrow, fun q => by simp_rw [hsym _ q]; exact hrow q⟩

/-- Exact old-cell and new-cell marginals of `factoryMeanCount / D`:
`∑ a, factoryMeanCount (α, a) / D = J₀⁻¹` and `∑ α, factoryMeanCount (α, a) / D = J⁻¹` identically! -/
theorem factoryMeanCount_marginals {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ)
    (hb : 0 < b i) (hτ : 0 ≤ τ i)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i) :
    let D := 2 ^ d i
    let J₀ := 2 ^ k i
    let J := slotsAt c D J₀
    (∀ α : Fin J₀, ∑ a : Fin J, factoryMeanCount lam (c := c) b τ d k i (α, a) / (D : ℝ) = (J₀ : ℝ)⁻¹) ∧
    (∀ a : Fin J, ∑ α : Fin J₀, factoryMeanCount lam (c := c) b τ d k i (α, a) / (D : ℝ) = (J : ℝ)⁻¹) := by
  dsimp only
  let D := 2 ^ d i
  let J₀ := 2 ^ k i
  let J := slotsAt c D J₀
  have hD : 0 < D := Nat.two_pow_pos (d i)
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos (k i)
  have hJ : 0 < J := slotsAt_pos (c := c) (D := D) hJ₀
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨hrow, hcol⟩ := physical_tagSemigroup_row_and_col_sum hl hb hD (τ := τ i)
  have hpart_new : ∀ f : Fin D → ℝ, (∑ a : Fin J, ∑ q ∈ newCellSet D J a, f q) = ∑ q : Fin D, f q := fun f => by
    have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin J))) (t := newCellSet D J) (f := f)
      (fun a _ b _ hab =>
        Finset.disjoint_filter.mpr fun q _ ha hb => hab (Fin.ext (ha.symm.trans hb)))
    rw [← h]; congr 1; ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, newCellSet, Finset.mem_filter, true_and, iff_true]
    have hqJ : 0 < D / J := Nat.div_pos (Nat.le_of_dvd hD hJD) hJ
    refine ⟨⟨q.val / (D / J), ?_⟩, rfl⟩
    rw [Nat.div_lt_iff_lt_mul hqJ, Nat.mul_div_cancel' hJD]; exact q.isLt
  have hpart_old : ∀ f : Fin D → ℝ, (∑ α : Fin J₀, ∑ p ∈ oldCellSet D J₀ α, f p) = ∑ p : Fin D, f p := fun f => by
    have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin J₀))) (t := oldCellSet D J₀) (f := f)
      (fun α _ β _ hαβ =>
        Finset.disjoint_filter.mpr fun p _ ha hb => hαβ (Fin.ext (ha.symm.trans hb)))
    rw [← h]; congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, oldCellSet, Finset.mem_filter, true_and, iff_true]
    have hq0 : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
    refine ⟨⟨p.val / (D / J₀), ?_⟩, rfl⟩
    rw [Nat.div_lt_iff_lt_mul hq0, Nat.mul_div_cancel' hJ₀D]; exact p.isLt
  constructor
  · intro α
    rw [← Finset.sum_div]
    simp_rw [physical_factoryMeanCount_eq_tagSemigroup hl b τ d k i hJ₀D hJD hτ α]
    rw [Finset.sum_comm]
    have hsum1 : (∑ p ∈ oldCellSet D J₀ α, ∑ a : Fin J, ∑ q ∈ newCellSet D J a,
          tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q) =
        ∑ p ∈ oldCellSet D J₀ α, (1 : ℝ) :=
      Finset.sum_congr rfl fun p _ => by rw [hpart_new, hrow p]
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, card_oldCellSet hD hJ₀ hJ₀D α,
      Nat.cast_div hJ₀D (Nat.cast_ne_zero.mpr hJ₀.ne')]
    field_simp [hDr]
  · intro a
    rw [← Finset.sum_div]
    simp_rw [physical_factoryMeanCount_eq_tagSemigroup hl b τ d k i hJ₀D hJD hτ _ a]
    have hsw : (∑ α : Fin J₀, ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
          tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q) =
        ∑ q ∈ newCellSet D J a, ∑ α : Fin J₀, ∑ p ∈ oldCellSet D J₀ α,
          tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q := by
      have hinner : ∀ α : Fin J₀, (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q) =
          ∑ q ∈ newCellSet D J a, ∑ p ∈ oldCellSet D J₀ α,
            tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q := fun _ => Finset.sum_comm
      simp_rw [hinner]; exact Finset.sum_comm
    rw [hsw]
    have hsum2 : (∑ q ∈ newCellSet D J a, ∑ α : Fin J₀, ∑ p ∈ oldCellSet D J₀ α,
          tagSemigroup (physicalSwapRates lam (b i) D) (τ i) p q) =
        ∑ q ∈ newCellSet D J a, (1 : ℝ) :=
      Finset.sum_congr rfl fun q _ => by rw [hpart_old, hcol q]
    rw [hsum2, Finset.sum_const, nsmul_eq_mul, mul_one, card_newCellSet hD hJ hJD a,
      Nat.cast_div hJD (Nat.cast_ne_zero.mpr hJ.ne')]
    field_simp [hDr]

/-- Contiguous `D`-cell union identity: `WallInverse.cut hl hD (k * (D / J₀)) = coarseEndpoint hl hJ₀ k hk`. -/
theorem cut_mul_div_eq_coarseEndpoint {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D) (k : ℕ) (hk : k ≤ J₀) :
    WallInverse.cut hl hD (k * (D / J₀)) = coarseEndpoint hl hJ₀ k hk := by
  have hkD : k * (D / J₀) ≤ D := by
    calc k * (D / J₀) ≤ J₀ * (D / J₀) := Nat.mul_le_mul_right _ hk
      _ = D := Nat.mul_div_cancel' hJ₀D
  apply (cumulative_geometry hl).2.1.injOn (WallInverse.cut_mem hl hD _) (coarseEndpoint_mem hl hJ₀ k hk)
  rw [WallInverse.cut_at hl hD _ hkD, coarseEndpoint_cumulative hl hJ₀ k hk,
    Nat.cast_mul, Nat.cast_div hJ₀D (by positivity)]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hJr : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  field_simp [hDr, hJr]

/-- Exact sum of `∫_{I_p} f dμ` over `p ∈ oldCellSet D J₀ α` equals `∫_{coarseCellSet α} f dμ`
(valid for any `f` continuous on `[-a, a]`, since `qLaw` has no atoms). -/
theorem sum_oldCellSet_setIntegral_eq {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D) (α : Fin J₀)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ p ∈ oldCellSet D J₀ α,
      ∫ x in Set.Icc (WallInverse.cut hl hD p.val) (WallInverse.cut hl hD (p.val + 1)), f x ∂(qLaw hl : Measure ℝ)) =
    ∫ x in coarseCellSet hl hJ₀ α, f x ∂(qLaw hl : Measure ℝ) := by
  let n₀ := D / J₀
  have hn₀ : 0 < n₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hcut_le : ∀ a b : ℕ, a ≤ b → b ≤ D → WallInverse.cut hl hD a ≤ WallInverse.cut hl hD b := by
    intro a b hab hbD
    apply ((cumulative_geometry hl).2.1.le_iff_le (WallInverse.cut_mem hl hD a) (WallInverse.cut_mem hl hD b)).mp
    rw [WallInverse.cut_at hl hD a (hab.trans hbD), WallInverse.cut_at hl hD b hbD]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  have hsum_range : (∑ p ∈ oldCellSet D J₀ α,
        ∫ x in Set.Icc (WallInverse.cut hl hD p.val) (WallInverse.cut hl hD (p.val + 1)), f x ∂μ) =
      ∑ t ∈ Finset.range n₀,
        ∫ x in Set.Icc (WallInverse.cut hl hD (α.val * n₀ + t))
          (WallInverse.cut hl hD (α.val * n₀ + t + 1)), f x ∂μ := by
    refine Finset.sum_bij (fun p _ => p.val - α.val * n₀) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.val / n₀ = α.val := by simpa [oldCellSet, n₀] using hp
      rw [Finset.mem_range]
      have h1 : α.val * n₀ ≤ p.val := by rw [← hp', mul_comm]; exact Nat.mul_div_le p.val n₀
      have h2 : p.val < α.val * n₀ + n₀ := by
        have h := Nat.lt_div_mul_add hn₀ (a := p.val); rw [hp', mul_comm] at h; linarith
      exact Nat.sub_lt_left_of_lt_add h1 h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.val / n₀ = α.val := by simpa [oldCellSet, n₀] using hp₁
      have h2 : p₂.val / n₀ = α.val := by simpa [oldCellSet, n₀] using hp₂
      have hl1 : α.val * n₀ ≤ p₁.val := by rw [← h1, mul_comm]; exact Nat.mul_div_le p₁.val n₀
      have hl2 : α.val * n₀ ≤ p₂.val := by rw [← h2, mul_comm]; exact Nat.mul_div_le p₂.val n₀
      have hval : p₁.val - α.val * n₀ = p₂.val - α.val * n₀ := heq
      exact Fin.ext (by omega)
    · intro t ht
      have ht' : t < n₀ := Finset.mem_range.mp ht
      have hlt : α.val * n₀ + t < D := by
        have h1 : (α.val + 1) * n₀ ≤ J₀ * n₀ := Nat.mul_le_mul_right n₀ α.isLt
        have h2 : J₀ * n₀ = D := Nat.mul_div_cancel' hJ₀D
        have h3 : α.val * n₀ + n₀ = (α.val + 1) * n₀ := by ring
        omega
      refine ⟨⟨α.val * n₀ + t, hlt⟩, ?_, by simp⟩
      simp only [oldCellSet, Finset.mem_filter, Finset.mem_univ, true_and, n₀]
      rw [mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt ht', add_zero]
    · intro p hp
      have h1 : p.val / n₀ = α.val := by simpa [oldCellSet, n₀] using hp
      have hl1 : α.val * n₀ ≤ p.val := by rw [← h1, mul_comm]; exact Nat.mul_div_le p.val n₀
      have hrew : α.val * n₀ + (p.val - α.val * n₀) = p.val := by omega
      rw [hrew]
  rw [hsum_range]
  have htele : ∀ m : ℕ, m ≤ n₀ →
      (∑ t ∈ Finset.range m,
        ∫ x in Set.Icc (WallInverse.cut hl hD (α.val * n₀ + t))
          (WallInverse.cut hl hD (α.val * n₀ + t + 1)), f x ∂μ) =
      ∫ x in Set.Ioc (WallInverse.cut hl hD (α.val * n₀))
        (WallInverse.cut hl hD (α.val * n₀ + m)), f x ∂μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hD_bd : α.val * n₀ + (m + 1) ≤ D := by
        have h1 : (α.val + 1) * n₀ ≤ J₀ * n₀ := Nat.mul_le_mul_right n₀ α.isLt
        have h2 : J₀ * n₀ = D := Nat.mul_div_cancel' hJ₀D; nlinarith
      have hle1 : WallInverse.cut hl hD (α.val * n₀) ≤ WallInverse.cut hl hD (α.val * n₀ + m) :=
        hcut_le _ _ (Nat.le_add_right _ _) (by omega)
      have hle2 : WallInverse.cut hl hD (α.val * n₀ + m) ≤ WallInverse.cut hl hD (α.val * n₀ + (m + 1)) :=
        hcut_le _ _ (by omega) hD_bd
      have hsub1 : Set.Ioc (WallInverse.cut hl hD (α.val * n₀)) (WallInverse.cut hl hD (α.val * n₀ + m)) ⊆
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
        ⟨(WallInverse.cut_mem hl hD _).1.trans hx.1.le, hx.2.trans (WallInverse.cut_mem hl hD _).2⟩
      have hsub2 : Set.Ioc (WallInverse.cut hl hD (α.val * n₀ + m)) (WallInverse.cut hl hD (α.val * n₀ + m + 1)) ⊆
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun x hx =>
        ⟨(WallInverse.cut_mem hl hD _).1.trans hx.1.le, hx.2.trans (WallInverse.cut_mem hl hD _).2⟩
      have hi1 : IntegrableOn f (Set.Ioc (WallInverse.cut hl hD (α.val * n₀)) (WallInverse.cut hl hD (α.val * n₀ + m))) μ :=
        (hf.integrableOn_compact isCompact_Icc).mono_set hsub1
      have hi2 : IntegrableOn f (Set.Ioc (WallInverse.cut hl hD (α.val * n₀ + m)) (WallInverse.cut hl hD (α.val * n₀ + m + 1))) μ :=
        (hf.integrableOn_compact isCompact_Icc).mono_set hsub2
      rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2,
        Set.Ioc_union_Ioc_eq_Ioc hle1 (by simpa only [add_assoc] using hle2), add_assoc]
  rw [htele n₀ le_rfl]
  have h1 : α.val * n₀ + n₀ = (α.val + 1) * n₀ := by ring
  rw [h1, cut_mul_div_eq_coarseEndpoint hl hD hJ₀ hJ₀D α.val α.isLt.le,
    cut_mul_div_eq_coarseEndpoint hl hD hJ₀ hJ₀D (α.val + 1) α.isLt]
  rfl

/-- Exact sum of `∫_{I_q} f dμ` over `q ∈ newCellSet D J a` equals `∫_{coarseCellSet a} f dμ`. -/
theorem sum_newCellSet_setIntegral_eq {lam : ℝ} (hl : 0 < lam) {D J : ℕ}
    (hD : 0 < D) (hJ : 0 < J) (hJD : J ∣ D) (a : Fin J)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ q ∈ newCellSet D J a,
      ∫ y in Set.Icc (WallInverse.cut hl hD q.val) (WallInverse.cut hl hD (q.val + 1)), f y ∂(qLaw hl : Measure ℝ)) =
    ∫ y in coarseCellSet hl hJ a, f y ∂(qLaw hl : Measure ℝ) := by
  have hset : newCellSet D J a = oldCellSet D J a := by
    ext q; simp [newCellSet, oldCellSet]
  rw [hset]
  exact sum_oldCellSet_setIntegral_eq hl hD hJ hJD a hf

/-- Positive-count (`m ≥ 1`) continuous Poisson-Mehler joint-cell weight:
`wtPM_pos hl hJ₀ hJ τ b (α, a) = ∑' m : ℕ, poissonWeight τ (m + 1) * ∫_{I_α} ∫_{I_a} mehlerKernel(exp(-(m+1)b)) dμ dμ`. -/
def wtPM_pos {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) (u : Fin J₀ × Fin J) : ℝ :=
  ∑' m : ℕ, poissonWeight τ (m + 1) *
    ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
      mehlerKernel lam (Real.exp (-(((m + 1 : ℕ) : ℝ) * b))) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

theorem wtPM_pos_nonneg {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b) (u : Fin J₀ × Fin J) :
    0 ≤ wtPM_pos hl hJ₀ hJ τ b u := by
  unfold wtPM_pos
  refine tsum_nonneg fun m => mul_nonneg (poissonWeight_nonneg hτ (m + 1)) ?_
  refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
  refine setIntegral_nonneg measurableSet_Ioc fun y hy => ?_
  have hr0 : 0 ≤ Real.exp (-(((m + 1 : ℕ) : ℝ) * b)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(((m + 1 : ℕ) : ℝ) * b)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  exact (mehlerKernel_pos_Icc hl hr0 hr1 (coarseCellSet_subset_Icc hl hJ₀ u.1 hx)
    (coarseCellSet_subset_Icc hl hJ u.2 hy)).le

/-- Exact `D`-sum identity connecting `cellAvg` to the coarse-by-fine integral of `mehlerKernel`. -/
theorem sum_old_new_cellAvg_eq_coarseIntegral {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    {t : ℝ} (ht : 0 < t) (α : Fin J₀) (a : Fin J) :
    (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, cellAvg hl hD t p q =
      ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hr0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : ∀ p q : Fin D, (D : ℝ)⁻¹ ^ 2 * cellAvg hl hD t p q =
      ∫ x in Set.Icc (WallInverse.cut hl hD p.val) (WallInverse.cut hl hD (p.val + 1)),
        ∫ y in Set.Icc (WallInverse.cut hl hD q.val) (WallInverse.cut hl hD (q.val + 1)),
          mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := fun p q => by
    unfold cellAvg; field_simp [hDr]
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hrew]
  have hcont_xy := mehlerKernel_continuousOn hl hr0 hr1
  have hinner_eq : ∀ p : Fin D,
      (∑ q ∈ newCellSet D J a,
        ∫ x in Set.Icc (WallInverse.cut hl hD p.val) (WallInverse.cut hl hD (p.val + 1)),
          ∫ y in Set.Icc (WallInverse.cut hl hD q.val) (WallInverse.cut hl hD (q.val + 1)),
            mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
      ∫ x in Set.Icc (WallInverse.cut hl hD p.val) (WallInverse.cut hl hD (p.val + 1)),
        ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (Real.exp (-t)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    intro p
    rw [← MeasureTheory.integral_finset_sum]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hxI : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
        ⟨(WallInverse.cut_mem hl hD p.val).1.trans hx.1,
         hx.2.trans (WallInverse.cut_mem hl hD (p.val + 1)).2⟩
      exact sum_newCellSet_setIntegral_eq hl hD hJ hJD a
        (hcont_xy.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩)
    · intro q _
      have hcont_q := mehlerKernel_mul_setIntegral_continuousOn hl hr0 hr1 measurableSet_Icc
        (fun y hy => ⟨(WallInverse.cut_mem hl hD q.val).1.trans hy.1, hy.2.trans (WallInverse.cut_mem hl hD (q.val + 1)).2⟩)
        (g := fun _ => (1 : ℝ)) continuousOn_const
      simp only [mul_one] at hcont_q
      exact (hcont_q.integrableOn_compact isCompact_Icc).mono_set fun x hx =>
        ⟨(WallInverse.cut_mem hl hD p.val).1.trans hx.1,
         hx.2.trans (WallInverse.cut_mem hl hD (p.val + 1)).2⟩
  simp_rw [hinner_eq]
  have hcont_outer := mehlerKernel_mul_setIntegral_continuousOn hl hr0 hr1 measurableSet_Ioc
    (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
  simp only [mul_one] at hcont_outer
  exact sum_oldCellSet_setIntegral_eq hl hD hJ₀ hJ₀D α hcont_outer

/-- **Exact `L¹` Discretization Error Between Physical `factoryMeanCount / D` and `wtPM_pos` (Pure `E_fast`):**
`∑ u, |factoryMeanCount u / D - wtPM_pos u| ≤ exp(-τ) + τ * mehlerLipConst lam * b⁻⁵ * Δ_D`! -/
theorem factoryMeanCount_sub_wtPM_pos_l1_le {lam c : ℝ} (hl : 0 < lam)
    (b τ : ℕ → ℝ) (d k : ℕ → ℕ) (i : ℕ) {Δ : ℝ}
    (hb0 : 0 < b i) (hb1 : b i ≤ 1) (hτ0 : 0 ≤ τ i)
    (hJ₀D : 2 ^ k i ∣ 2 ^ d i) (hJD : slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i)
    (hΔ : ∀ l : Fin (2 ^ d i), width hl (Nat.two_pow_pos (d i)) l ≤ Δ) :
    let D := 2 ^ d i
    let J₀ := 2 ^ k i
    let J := slotsAt c D J₀
    ∑ u : Fin J₀ × Fin J,
      |factoryMeanCount lam (c := c) b τ d k i u / (D : ℝ) -
        wtPM_pos hl (Nat.two_pow_pos (k i)) (slotsAt_pos (c := c) (D := D) (Nat.two_pow_pos (k i)))
          (τ i) (b i) u| ≤
      Real.exp (-τ i) + τ i * (mehlerLipConst lam * ((b i) ^ 5)⁻¹ * Δ) := by
  dsimp only
  let D := 2 ^ d i
  let J₀ := 2 ^ k i
  let J := slotsAt c D J₀
  have hD : 0 < D := Nat.two_pow_pos (d i)
  have hJ₀ : 0 < J₀ := Nat.two_pow_pos (k i)
  have hJ : 0 < J := slotsAt_pos (c := c) (D := D) hJ₀
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let P : Matrix (Fin D) (Fin D) ℝ := Matrix.of (physicalSwapRates lam (b i) D)
  let L_err : ℝ := mehlerLipConst lam * ((b i) ^ 5)⁻¹ * Δ
  have hΔ0 : 0 ≤ Δ := (sub_pos.mpr (WallInverse.adjacent hl hD ⟨0, hD⟩).1).le.trans (hΔ ⟨0, hD⟩)
  have hL0 : 0 ≤ L_err := mul_nonneg (mul_nonneg (mehlerLipConst_pos hl).le (by positivity)) hΔ0
  have hP_bd : ∀ (m : ℕ) (p q : Fin D), 0 ≤ (P ^ m) p q ∧ (P ^ m) p q ≤ 1 := by
    have hst : ∀ n : ℕ, (∀ p q, 0 ≤ (P ^ n) p q) ∧ (∀ p, ∑ q, (P ^ n) p q = 1) := by
      intro n; induction n with
      | zero => exact ⟨fun p q => by by_cases h : p = q <;> simp [h], fun p => by simp [Matrix.one_apply]⟩
      | succ n ih =>
        refine ⟨fun p q => ?_, fun p => ?_⟩
        · rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun r _ => mul_nonneg (ih.1 p r) (physicalSwapRates_nonneg lam (b i) D r q)
        · rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
          have h1 : ∀ r, ∑ q : Fin D, (P ^ n) p r * P r q = (P ^ n) p r := fun r => by
            rw [← Finset.mul_sum, show ∑ q : Fin D, P r q = 1 from physicalSwapRates_row_sum hl hb0 hD r, mul_one]
          simp_rw [h1]; exact ih.2 p
    intro m p q
    exact ⟨(hst m).1 p q, (Finset.single_le_sum (fun r _ => (hst m).1 p r) (Finset.mem_univ q)).trans_eq ((hst m).2 p)⟩
  have hentry : ∀ (α : Fin J₀) (a : Fin J),
      |factoryMeanCount lam (c := c) b τ d k i (α, a) / (D : ℝ) - wtPM_pos hl hJ₀ hJ (τ i) (b i) (α, a)| ≤
        (D : ℝ)⁻¹ * Real.exp (-τ i) *
          (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (1 : Matrix (Fin D) (Fin D) ℝ) p q) +
        (D : ℝ)⁻¹ ^ 2 * ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * (τ i * L_err) := by
    intro α a
    rw [physical_factoryMeanCount_eq_tagSemigroup hl b τ d k i hJ₀D hJD hτ0 α a]
    have htag : ∀ p q : Fin (2 ^ d i),
        tagSemigroup (physicalSwapRates lam (b i) (2 ^ d i)) (τ i) p q =
          ∑' m : ℕ, poissonWeight (τ i) m * (P ^ m) p q :=
      physical_tagSemigroup_eq_poisson_pow hl hb0 hD
    simp_rw [htag]
    have hsum_pq : ∀ p q : Fin D, Summable (fun m : ℕ => poissonWeight (τ i) m * (P ^ m) p q) := fun p q =>
      (poissonWeight_summable (τ i)).of_nonneg_of_le
        (fun m => mul_nonneg (poissonWeight_nonneg hτ0 m) (hP_bd m p q).1)
        (fun m => mul_le_of_le_one_right (poissonWeight_nonneg hτ0 m) (hP_bd m p q).2)
    have hsplit_lhs : (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
          ∑' m : ℕ, poissonWeight (τ i) m * (P ^ m) p q) / (D : ℝ) =
        (D : ℝ)⁻¹ * Real.exp (-τ i) *
          (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (1 : Matrix (Fin D) (Fin D) ℝ) p q) +
        ∑' m : ℕ, poissonWeight (τ i) (m + 1) *
          ((D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q) := by
      have h1 : ∀ p q : Fin D, (∑' m : ℕ, poissonWeight (τ i) m * (P ^ m) p q) =
          Real.exp (-τ i) * (1 : Matrix (Fin D) (Fin D) ℝ) p q +
          ∑' m : ℕ, poissonWeight (τ i) (m + 1) * (P ^ (m + 1)) p q := fun p q => by
        rw [(hsum_pq p q).tsum_eq_zero_add]; simp [poissonWeight]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hts_swap : (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            ∑' m : ℕ, poissonWeight (τ i) (m + 1) * (P ^ (m + 1)) p q) =
          ∑' m : ℕ, poissonWeight (τ i) (m + 1) *
            ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q := by
        have hsum1 : ∀ p q : Fin D, Summable (fun m : ℕ => poissonWeight (τ i) (m + 1) * (P ^ (m + 1)) p q) :=
          fun p q => (hsum_pq p q).comp_injective Nat.succ_injective
        have hinner : ∀ p : Fin D, (∑ q ∈ newCellSet D J a,
              ∑' m : ℕ, poissonWeight (τ i) (m + 1) * (P ^ (m + 1)) p q) =
            ∑' m : ℕ, ∑ q ∈ newCellSet D J a, poissonWeight (τ i) (m + 1) * (P ^ (m + 1)) p q := fun p =>
          (Summable.tsum_finsetSum fun q _ => hsum1 p q).symm
        simp_rw [hinner]
        rw [← Summable.tsum_finsetSum fun p _ => summable_sum fun q _ => hsum1 p q]
        refine tsum_congr fun m => by simp_rw [← Finset.mul_sum]
      rw [hts_swap, div_eq_inv_mul, mul_add, ← tsum_mul_left]
      congr 1; · ring
      · refine tsum_congr fun m => by ring
    rw [hsplit_lhs]
    have hwt_eq : wtPM_pos hl hJ₀ hJ (τ i) (b i) (α, a) =
        ∑' m : ℕ, poissonWeight (τ i) (m + 1) *
          ((D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q) := by
      unfold wtPM_pos
      refine tsum_congr fun m => ?_
      rw [sum_old_new_cellAvg_eq_coarseIntegral hl hD hJ₀ hJ hJ₀D hJD (by positivity) α a]
    rw [hwt_eq, add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by by_cases h : p = q <;> simp [Matrix.one_apply, h]))]
    · have hsA : Summable (fun m : ℕ => poissonWeight (τ i) (m + 1) *
          ((D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q)) := by
        refine (((poissonWeight_summable (τ i)).comp_injective Nat.succ_injective).mul_right (D : ℝ)).of_nonneg_of_le
          (fun m => mul_nonneg (poissonWeight_nonneg hτ0 _) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => (hP_bd _ p q).1)))
          (fun m => mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hτ0 _))
        have hsum_le : (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q) ≤ (D : ℝ) ^ 2 := by
          calc _ ≤ ∑ _p : Fin D, ∑ _q : Fin D, (1 : ℝ) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => (hP_bd _ _ _).1)).trans ?_
                exact Finset.sum_le_sum fun p _ =>
                  (Finset.sum_le_sum fun q _ => (hP_bd _ p q).2).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le_one)
            _ = (D : ℝ) ^ 2 := by simp [sq]
        calc (D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q
            ≤ (D : ℝ)⁻¹ * (D : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (D : ℝ) := by field_simp [hDr]
      have hsB : Summable (fun m : ℕ => poissonWeight (τ i) (m + 1) *
          ((D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q)) := by
        refine ((poissonWeight_summable (τ i)).comp_injective Nat.succ_injective).of_nonneg_of_le
          (fun m => by
            rw [sum_old_new_cellAvg_eq_coarseIntegral hl hD hJ₀ hJ hJ₀D hJD (by positivity) α a]
            have hr0 := (Real.exp_pos (-(((m + 1 : ℕ) : ℝ) * b i))).le
            have hr1 : Real.exp (-(((m + 1 : ℕ) : ℝ) * b i)) < 1 :=
              Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb0))
            exact mul_nonneg (poissonWeight_nonneg hτ0 _)
              (setIntegral_nonneg measurableSet_Ioc fun x hx => setIntegral_nonneg measurableSet_Ioc fun y hy =>
                (mehlerKernel_pos_Icc hl hr0 hr1 (coarseCellSet_subset_Icc hl hJ₀ α hx) (coarseCellSet_subset_Icc hl hJ a hy)).le))
          (fun m => by
            rw [sum_old_new_cellAvg_eq_coarseIntegral hl hD hJ₀ hJ hJ₀D hJD (by positivity) α a]
            have hr0 := (Real.exp_pos (-(((m + 1 : ℕ) : ℝ) * b i))).le
            have hr1 : Real.exp (-(((m + 1 : ℕ) : ℝ) * b i)) < 1 :=
              Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb0))
            have hcont := mehlerKernel_continuousOn hl hr0 hr1
            have hco := mehlerKernel_mul_setIntegral_continuousOn hl hr0 hr1 measurableSet_Ioc
              (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
            simp only [mul_one] at hco
            have hle1 : (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
                  mehlerKernel lam (Real.exp (-(((m + 1 : ℕ) : ℝ) * b i))) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) ≤ 1 := by
              calc _ ≤ ∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂(qLaw hl : Measure ℝ) := by
                    refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set
                      (coarseCellSet_subset_Icc hl hJ₀ α)) (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
                    have h1 : (∫ y, mehlerKernel lam (Real.exp (-(((m + 1 : ℕ) : ℝ) * b i))) x y ∂(qLaw hl : Measure ℝ)) = 1 := by
                      simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl hr0 hr1 0
                        (coarseCellSet_subset_Icc hl hJ₀ α hx)
                    rw [← h1]
                    exact setIntegral_le_integral
                      (qLaw_integrable_of_continuousOn hl
                        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
                          ⟨coarseCellSet_subset_Icc hl hJ₀ α hx, hy⟩))
                      ((qLaw_ae_mem_Icc hl).mono fun y hy =>
                        (mehlerKernel_pos_Icc hl hr0 hr1 (coarseCellSet_subset_Icc hl hJ₀ α hx) hy).le)
                _ ≤ 1 := by
                    have h1 : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂(qLaw hl : Measure ℝ)) = (J₀ : ℝ)⁻¹ := by
                      have hi : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂(qLaw hl : Measure ℝ)) =
                          ∫ x, coarseCellInd hl hJ₀ α x ∂(qLaw hl : Measure ℝ) := by
                        unfold coarseCellInd coarseCellSet
                        rw [MeasureTheory.integral_indicator measurableSet_Ioc]
                      rw [hi]; exact integral_coarseCellInd hl hJ₀ α
                    rw [h1]
                    exact inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)
            exact mul_le_of_le_one_right (poissonWeight_nonneg hτ0 _) hle1)
      rw [← hsA.tsum_sub hsB]
      have hterm_bd : ∀ m : ℕ,
          |poissonWeight (τ i) (m + 1) * ((D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q) -
            poissonWeight (τ i) (m + 1) * ((D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
              cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q)| ≤
          (D : ℝ)⁻¹ ^ 2 * ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * L_err *
            (poissonWeight (τ i) (m + 1) * ((m + 1 : ℕ) : ℝ)) := fun m => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ0 _)]
        have hrew2 : (D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q -
              (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
                cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q =
            (D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
              ((D : ℝ) * (P ^ (m + 1)) p q - cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q) := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; field_simp [hDr]
        rw [hrew2, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hdisc_sum : |∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
              ((D : ℝ) * (P ^ (m + 1)) p q - cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q)| ≤
            ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * (((m + 1 : ℕ) : ℝ) * L_err) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ p ∈ oldCellSet D J₀ α, |∑ q ∈ newCellSet D J a, _|
              ≤ ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (((m + 1 : ℕ) : ℝ) * L_err) := by
                refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun q _ => ?_)
                have h1 := physical_pow_discretization_bound hl hb0 hb1 hD hΔ (m + 1) (Nat.succ_pos m) p q
                exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hL0)
            _ = ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * (((m + 1 : ℕ) : ℝ) * L_err) := by
                simp [mul_assoc]
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdisc_sum (sq_nonneg ((D : ℝ)⁻¹)))
          (poissonWeight_nonneg hτ0 (m + 1))
        refine h1.trans_eq ?_; ring
      have hsum_maj : Summable (fun m : ℕ =>
          (D : ℝ)⁻¹ ^ 2 * ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * L_err *
            (poissonWeight (τ i) (m + 1) * ((m + 1 : ℕ) : ℝ))) := by
        have h1 : Summable (fun m : ℕ => poissonWeight (τ i) (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
          have hs : Summable (fun m : ℕ => τ i * poissonWeight (τ i) m) := (poissonWeight_summable (τ i)).mul_left _
          refine hs.congr fun m => ?_
          unfold poissonWeight; rw [pow_succ', Nat.factorial_succ]; push_cast
          field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]
        exact h1.mul_left _
      have hts_m : (∑' m : ℕ, poissonWeight (τ i) (m + 1) * ((m + 1 : ℕ) : ℝ)) = τ i := by
        have hrew : (fun m : ℕ => poissonWeight (τ i) (m + 1) * ((m + 1 : ℕ) : ℝ)) =
            fun m => τ i * poissonWeight (τ i) m := funext fun m => by
          unfold poissonWeight; rw [pow_succ', Nat.factorial_succ]; push_cast
          field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]
        rw [hrew, tsum_mul_left, poissonWeight_tsum, mul_one]
      have hfn : Summable (fun m : ℕ => ‖poissonWeight (τ i) (m + 1) *
            ((D : ℝ)⁻¹ * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (P ^ (m + 1)) p q) -
          poissonWeight (τ i) (m + 1) * ((D : ℝ)⁻¹ ^ 2 * ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
            cellAvg hl hD (((m + 1 : ℕ) : ℝ) * b i) p q)‖) :=
        hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hterm_bd m)
      rw [← Real.norm_eq_abs]
      calc ‖∑' m : ℕ, _‖ ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hfn
        _ ≤ ∑' m : ℕ, _ := Summable.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs] using hterm_bd m) hfn hsum_maj
        _ = (D : ℝ)⁻¹ ^ 2 * ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * (τ i * L_err) := by
            rw [tsum_mul_left, hts_m]; ring
  rw [Fintype.sum_prod_type]
  calc ∑ α : Fin J₀, ∑ a : Fin J,
        |factoryMeanCount lam (c := c) b τ d k i (α, a) / (D : ℝ) - wtPM_pos hl hJ₀ hJ (τ i) (b i) (α, a)|
      ≤ ∑ α : Fin J₀, ∑ a : Fin J,
          ((D : ℝ)⁻¹ * Real.exp (-τ i) *
            (∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a, (1 : Matrix (Fin D) (Fin D) ℝ) p q) +
           (D : ℝ)⁻¹ ^ 2 * ((oldCellSet D J₀ α).card : ℝ) * ((newCellSet D J a).card : ℝ) * (τ i * L_err)) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => hentry α a
    _ = Real.exp (-τ i) + τ i * L_err := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.mul_sum]
          have hpart_new : ∀ f : Fin D → ℝ, (∑ a : Fin J, ∑ q ∈ newCellSet D J a, f q) = ∑ q : Fin D, f q := fun f => by
            have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin J))) (t := newCellSet D J) (f := f)
              (fun a _ b _ hab => Finset.disjoint_filter.mpr fun q _ ha hb => hab (Fin.ext (ha.symm.trans hb)))
            rw [← h]; congr 1; ext q
            simp only [Finset.mem_biUnion, Finset.mem_univ, newCellSet, Finset.mem_filter, true_and, iff_true]
            have hqJ : 0 < D / J := Nat.div_pos (Nat.le_of_dvd hD hJD) hJ
            refine ⟨⟨q.val / (D / J), ?_⟩, rfl⟩
            rw [Nat.div_lt_iff_lt_mul hqJ, Nat.mul_div_cancel' hJD]; exact q.isLt
          have hpart_old : ∀ f : Fin D → ℝ, (∑ α : Fin J₀, ∑ p ∈ oldCellSet D J₀ α, f p) = ∑ p : Fin D, f p := fun f => by
            have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin J₀))) (t := oldCellSet D J₀) (f := f)
              (fun α _ β _ hαβ => Finset.disjoint_filter.mpr fun p _ ha hb => hαβ (Fin.ext (ha.symm.trans hb)))
            rw [← h]; congr 1; ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, oldCellSet, Finset.mem_filter, true_and, iff_true]
            have hq0 : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hD hJ₀D) hJ₀
            refine ⟨⟨p.val / (D / J₀), ?_⟩, rfl⟩
            rw [Nat.div_lt_iff_lt_mul hq0, Nat.mul_div_cancel' hJ₀D]; exact p.isLt
          have hsw : ∀ α : Fin J₀, (∑ a : Fin J, ∑ p ∈ oldCellSet D J₀ α, ∑ q ∈ newCellSet D J a,
                (1 : Matrix (Fin D) (Fin D) ℝ) p q) =
              ∑ p ∈ oldCellSet D J₀ α, ∑ q : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) p q := fun α => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => hpart_new _
          simp_rw [hsw, hpart_old]
          have h1 : (∑ p : Fin D, ∑ q : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) p q) = (D : ℝ) := by
            simp [Matrix.one_apply]
          rw [h1]; field_simp [hDr]
        · have hJ₀r : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
          have hJr : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
          have hc_old : ∀ α : Fin J₀, ((oldCellSet D J₀ α).card : ℝ) = (D : ℝ) / (J₀ : ℝ) := fun α => by
            rw [card_oldCellSet hD hJ₀ hJ₀D α, Nat.cast_div hJ₀D hJ₀r]
          have hc_new : ∀ a : Fin J, ((newCellSet D J a).card : ℝ) = (D : ℝ) / (J : ℝ) := fun a => by
            rw [card_newCellSet hD hJ hJD a, Nat.cast_div hJD hJr]
          simp_rw [hc_old, hc_new]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hDr, hJ₀r, hJr]

/-- **Exact `orthoQHermite` Mode Transport on `wtPM_pos` (Zero `h` Loss on `E_slow`):**
for every `n : ℕ` and coarse cell `α : Fin J₀`,
`|∑ a, wtPM_pos (α, a) * e_n(newCellRep a) - (poissonMehlerEigen τ b n - exp(-τ)) * J₀⁻¹ * cellProbAvg α e_n|
  ≤ (n + 1)³ * (a * B_q³)⁻¹ * coarseMeshDiam hl hJ * J₀⁻¹`. -/
theorem sum_new_wtPM_pos_mul_orthoQHermite_sub {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b)
    (n : ℕ) (α : Fin J₀) :
    |∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam n (newCellRep hl hJ a) -
      (poissonMehlerEigen τ b n - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
        cellProbAvg hl hJ₀ α (orthoQHermite lam n)| ≤
      ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ *
        coarseMeshDiam hl hJ * (J₀ : ℝ)⁻¹ := by
  let μ : Measure ℝ := qLaw hl
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hBq : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  let r (m : ℕ) : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) * b))
  have hr0 : ∀ m, 0 ≤ r m := fun m => (Real.exp_pos _).le
  have hr1 : ∀ m, r m < 1 := fun m =>
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  have hce_le : ∀ {p q : ℕ} (hpq : p ≤ q) (hp : p ≤ J) (hq : q ≤ J),
      coarseEndpoint hl hJ p hp ≤ coarseEndpoint hl hJ q hq := fun hpq hp hq => by
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · exact (coarseEndpoint_strictMono hl hJ hp hq hlt).le
    · exact le_rfl
  have hpart_J : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
      (∑ a : Fin J, ∫ y in coarseCellSet hl hJ a, f y ∂μ) = ∫ y, f y ∂μ := fun f hf => by
    have hdisj : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (coarseCellSet hl hJ) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      have hlt_or : a.val + 1 ≤ b.val ∨ b.val + 1 ≤ a.val := by
        have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
      rcases hlt_or with h | h
      · have hle := hce_le h a.isLt b.isLt.le; linarith [hya.2, hyb.1]
      · have hle := hce_le h b.isLt a.isLt.le; linarith [hyb.2, hya.1]
    have hbiU : (∫ y in ⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a, f y ∂μ) =
        ∑ a : Fin J, ∫ y in coarseCellSet hl hJ a, f y ∂μ :=
      MeasureTheory.integral_biUnion_finset (μ := μ) Finset.univ
        (fun a _ => measurableSet_Ioc) hdisj
        (fun a _ => (hf.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a))
    rw [← hbiU]
    have hunion : (⋃ a ∈ (Finset.univ : Finset (Fin J)), coarseCellSet hl hJ a) =
        Set.Ioc (-bohrRawRadius lam) (bohrRawRadius lam) := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨(coarseEndpoint_mem hl hJ a.val a.isLt.le).1.trans_lt ha.1,
               ha.2.trans (coarseEndpoint_mem hl hJ (a.val + 1) a.isLt).2⟩
      · intro hy; exact exists_mem_coarseCellSet_of_mem_Ioc hl hJ hy
    rw [hunion]
    exact MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      ((qLaw_ae_mem_Ioc hl).mono fun y hy hnot => (hnot hy).elim)
  have hcell_int_le : ∀ (m : ℕ) (a : Fin J),
      0 ≤ (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) ∧
      (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) ≤ (J₀ : ℝ)⁻¹ := fun m a => by
    have hcont := mehlerKernel_continuousOn hl (hr0 m) (hr1 m)
    have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
      (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
    simp only [mul_one] at hco
    constructor
    · exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
        setIntegral_nonneg measurableSet_Ioc fun y hy =>
          (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) (coarseCellSet_subset_Icc hl hJ₀ α hx) (coarseCellSet_subset_Icc hl hJ a hy)).le
    · calc _ ≤ ∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ := by
            refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set
              (coarseCellSet_subset_Icc hl hJ₀ α)) (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
            have h1 : (∫ y, mehlerKernel lam (r m) x y ∂μ) = 1 := by
              simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 m) (hr1 m) 0
                (coarseCellSet_subset_Icc hl hJ₀ α hx)
            rw [← h1]
            exact setIntegral_le_integral
              (qLaw_integrable_of_continuousOn hl
                (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
                  ⟨coarseCellSet_subset_Icc hl hJ₀ α hx, hy⟩))
              ((qLaw_ae_mem_Icc hl).mono fun y hy =>
                (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) (coarseCellSet_subset_Icc hl hJ₀ α hx) hy).le)
        _ = (J₀ : ℝ)⁻¹ := by
            have h1 : (∫ x in coarseCellSet hl hJ₀ α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ α x ∂μ := by
              unfold coarseCellInd coarseCellSet
              rw [MeasureTheory.integral_indicator measurableSet_Ioc]
            rw [h1]; exact integral_coarseCellInd hl hJ₀ α
  have hsum_a : ∀ a : Fin J, Summable (fun m : ℕ => poissonWeight τ (m + 1) *
      (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a, mehlerKernel lam (r m) x y ∂μ ∂μ) *
      orthoQHermite lam n (newCellRep hl hJ a)) := fun a => by
    refine (((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right
        ((J₀ : ℝ)⁻¹ * |orthoQHermite lam n (newCellRep hl hJ a)|)).of_norm_bounded fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _),
      abs_of_nonneg (hcell_int_le m a).1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcell_int_le m a).2 (abs_nonneg _))
      (poissonWeight_nonneg hτ _)
  have hlhs : (∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam n (newCellRep hl hJ a)) =
      ∑' m : ℕ, poissonWeight τ (m + 1) *
        ∑ a : Fin J, (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ ∂μ) := by
    have h1 : ∀ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (α, a) * orthoQHermite lam n (newCellRep hl hJ a) =
        ∑' m : ℕ, poissonWeight τ (m + 1) *
          (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y ∂μ ∂μ) * orthoQHermite lam n (newCellRep hl hJ a) := fun a => by
      unfold wtPM_pos; rw [← tsum_mul_right]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun a _ => hsum_a a]
    refine tsum_congr fun m => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [integral_mul_const]
  have hrhs_m : ∀ (k : ℕ) (m : ℕ),
      (r m) ^ k * (J₀ : ℝ)⁻¹ * cellProbAvg hl hJ₀ α (orthoQHermite lam k) =
      ∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (r m) x y * orthoQHermite lam k y ∂μ ∂μ := fun k m => by
    have hcont := mehlerKernel_continuousOn hl (hr0 m) (hr1 m)
    have hcont_ek : ContinuousOn (orthoQHermite lam k) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      (orthoQHermite_continuous lam k).continuousOn
    have hswap : (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (r m) x y * orthoQHermite lam k y ∂μ ∂μ) =
        ∫ x in coarseCellSet hl hJ₀ α, ∑ a : Fin J, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (r m) x y * orthoQHermite lam k y ∂μ ∂μ := by
      rw [← MeasureTheory.integral_finset_sum]
      intro a _
      exact ((mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
        (coarseCellSet_subset_Icc hl hJ a) hcont_ek).integrableOn_compact isCompact_Icc).mono_set
        (coarseCellSet_subset_Icc hl hJ₀ α)
    rw [hswap]
    have heig : ∫ x in coarseCellSet hl hJ₀ α,
          (∑ a : Fin J, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam k y ∂μ) ∂μ =
        ∫ x in coarseCellSet hl hJ₀ α, (r m) ^ k * orthoQHermite lam k x ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hxI := coarseCellSet_subset_Icc hl hJ₀ α hx
      rw [hpart_J (fun y => mehlerKernel lam (r m) x y * orthoQHermite lam k y)
        ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩).mul hcont_ek)]
      have hcomm : (fun y => mehlerKernel lam (r m) x y * orthoQHermite lam k y) =
          fun y => orthoQHermite lam k y * mehlerKernel lam (r m) x y := funext fun y => mul_comm _ _
      rw [hcomm, orthoQHermite_mehler_eigen hl (hr0 m) (hr1 m) k hxI]
    rw [heig, integral_const_mul]
    unfold cellProbAvg
    have hJ₀r : (J₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
    have hind : (∫ x, coarseCellInd hl hJ₀ α x * orthoQHermite lam k x ∂μ) =
        ∫ x in coarseCellSet hl hJ₀ α, orthoQHermite lam k x ∂μ := by
      unfold coarseCellInd
      have hrew : (fun x => (coarseCellSet hl hJ₀ α).indicator (fun _ => (1 : ℝ)) x * orthoQHermite lam k x) =
          (coarseCellSet hl hJ₀ α).indicator (orthoQHermite lam k) := by
        funext x; by_cases hx : x ∈ coarseCellSet hl hJ₀ α <;> simp [hx]
      rw [hrew]; unfold coarseCellSet; exact MeasureTheory.integral_indicator measurableSet_Ioc
    rw [hind]; field_simp [hJ₀r]
  have hrhs_tsum : (poissonMehlerEigen τ b n - Real.exp (-τ)) * (J₀ : ℝ)⁻¹ *
        cellProbAvg hl hJ₀ α (orthoQHermite lam n) =
      ∑' m : ℕ, poissonWeight τ (m + 1) *
        ∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ ∂μ := by
    have hpm_id : poissonMehlerEigen τ b n - Real.exp (-τ) =
        ∑' m : ℕ, poissonWeight τ (m + 1) * (r m) ^ n := by
      have hs : Summable (fun m : ℕ => poissonWeight τ m * Real.exp (-(m : ℝ) * b * (n : ℝ))) := by
        refine (poissonWeight_summable τ).of_norm_bounded fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ m), abs_of_pos (Real.exp_pos _)]
        refine mul_le_of_le_one_right (poissonWeight_nonneg hτ m) (Real.exp_le_one_iff.mpr ?_)
        have : 0 ≤ (m : ℝ) * b * (n : ℝ) := by positivity
        linarith
      unfold poissonMehlerEigen
      rw [hs.tsum_eq_zero_add]
      have h0 : poissonWeight τ 0 * Real.exp (-((0 : ℕ) : ℝ) * b * (n : ℝ)) = Real.exp (-τ) := by
        simp [poissonWeight]
      rw [h0, add_sub_cancel_left]
      refine tsum_congr fun m => ?_
      congr 1; dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpm_id, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← hrhs_m n m]; ring
  have hs_rhs : Summable (fun m : ℕ => poissonWeight τ (m + 1) *
      ∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ ∂μ) := by
    simp_rw [← hrhs_m n]
    refine (((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right
      ((J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam n)|)).of_norm_bounded fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _),
      abs_of_nonneg (pow_nonneg (hr0 m) n), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (J₀ : ℝ)⁻¹)]
    have hrpow : (r m) ^ n ≤ 1 := pow_le_one₀ (hr0 m) (hr1 m).le
    have hpw : 0 ≤ poissonWeight τ (m + 1) := poissonWeight_nonneg hτ (m + 1)
    calc _ ≤ poissonWeight τ (m + 1) * (1 * (J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam n)|) := by gcongr
      _ = poissonWeight τ (m + 1) * ((J₀ : ℝ)⁻¹ * |cellProbAvg hl hJ₀ α (orthoQHermite lam n)|) := by ring
  have hs_lhs : Summable (fun m : ℕ => poissonWeight τ (m + 1) *
      ∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ ∂μ) := by
    have h1 := summable_sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) => hsum_a a
    refine h1.congr fun m => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by simp_rw [integral_mul_const]
  rw [hlhs, hrhs_tsum, ← hs_lhs.tsum_sub hs_rhs]
  let L_n : ℝ := ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * coarseMeshDiam hl hJ
  have hLn_nn : 0 ≤ L_n := mul_nonneg (by positivity) (coarseMeshDiam_nonneg hl hJ)
  have hterm_m : ∀ m : ℕ,
      |poissonWeight τ (m + 1) *
          (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ ∂μ) -
        poissonWeight τ (m + 1) *
          (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ ∂μ)| ≤
      poissonWeight τ (m + 1) * (L_n * (J₀ : ℝ)⁻¹) := fun m => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (poissonWeight_nonneg hτ _)]
    refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hτ _)
    rw [← Finset.sum_sub_distrib]
    have hcont := mehlerKernel_continuousOn hl (hr0 m) (hr1 m)
    have hcont_en : ContinuousOn (orthoQHermite lam n) (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
      (orthoQHermite_continuous lam n).continuousOn
    have hdiff_a : ∀ a : Fin J,
        |(∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ ∂μ) -
         (∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ ∂μ)| ≤
        L_n * ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
          mehlerKernel lam (r m) x y ∂μ ∂μ := fun a => by
      have hi1 : IntegrableOn (fun x => ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ) (coarseCellSet hl hJ₀ α) μ :=
        ((mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
          (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => orthoQHermite lam n (newCellRep hl hJ a))
          continuousOn_const).integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ α)
      have hi2 : IntegrableOn (fun x => ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ) (coarseCellSet hl hJ₀ α) μ :=
        ((mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
          (coarseCellSet_subset_Icc hl hJ a) hcont_en).integrableOn_compact isCompact_Icc).mono_set
          (coarseCellSet_subset_Icc hl hJ₀ α)
      have hco1 := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 m) (hr1 m) measurableSet_Ioc
        (coarseCellSet_subset_Icc hl hJ a) (g := fun _ => (1 : ℝ)) continuousOn_const
      simp only [mul_one] at hco1
      have hi3 : IntegrableOn (fun x => L_n * ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y ∂μ) (coarseCellSet hl hJ₀ α) μ :=
        ((hco1.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ α)).const_mul L_n
      rw [← integral_sub hi1 hi2, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (hi1.sub hi2).abs hi3 measurableSet_Ioc fun x hx => ?_)
      have hxI := coarseCellSet_subset_Icc hl hJ₀ α hx
      have hy1 : IntegrableOn (fun y => mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a))
          (coarseCellSet hl hJ a) μ :=
        (((hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩).mul
          continuousOn_const).integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a)
      have hy2 : IntegrableOn (fun y => mehlerKernel lam (r m) x y * orthoQHermite lam n y)
          (coarseCellSet hl hJ a) μ :=
        (((hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hxI, hy⟩).mul
          hcont_en).integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a)
      have hy3 : IntegrableOn (fun y => L_n * mehlerKernel lam (r m) x y) (coarseCellSet hl hJ a) μ :=
        ((continuousOn_const.mul (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
          ⟨hxI, hy⟩)).integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ a)
      rw [← integral_sub hy1 hy2, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on (hy1.sub hy2).abs hy3 measurableSet_Ioc fun y hy => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) hxI (coarseCellSet_subset_Icc hl hJ a hy)).le,
        mul_comm L_n]
      refine mul_le_mul_of_nonneg_left ?_ (mehlerKernel_pos_Icc hl (hr0 m) (hr1 m) hxI (coarseCellSet_subset_Icc hl hJ a hy)).le
      have hlip := orthoQHermite_lipschitz hl n (newCellRep_mem hl hJ a) (coarseCellSet_subset_Icc hl hJ a hy)
      have hdist : |newCellRep hl hJ a - y| ≤ coarseMeshDiam hl hJ := by
        have hlo := hy.1.le
        have hhi := hy.2
        have hrep : coarseEndpoint hl hJ a.val a.isLt.le ≤ newCellRep hl hJ a ∧
            newCellRep hl hJ a ≤ coarseEndpoint hl hJ (a.val + 1) a.isLt := by
          have hle := hce_le (Nat.le_succ a.val) a.isLt.le a.isLt
          unfold newCellRep; constructor <;> linarith
        have hw : coarseEndpoint hl hJ (a.val + 1) a.isLt - coarseEndpoint hl hJ a.val a.isLt.le ≤
            coarseMeshDiam hl hJ := by
          rw [← width_eq_coarseEndpoint_sub hl hJ a]; exact width_le_coarseMeshDiam hl hJ a
        rw [abs_le]; constructor <;> linarith
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    calc _ ≤ ∑ a : Fin J, L_n * ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
              mehlerKernel lam (r m) x y ∂μ ∂μ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hdiff_a a)
      _ = L_n * ∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
            mehlerKernel lam (r m) x y ∂μ ∂μ := (Finset.mul_sum _ _ _).symm
      _ = L_n * (J₀ : ℝ)⁻¹ := by
          congr 1
          have h0 := (hrhs_m 0 m).symm
          simp only [orthoQHermite_zero, mul_one, pow_zero, one_mul] at h0
          rw [h0]
          have hc0 : cellProbAvg hl hJ₀ α (orthoQHermite lam 0) = 1 := by
            unfold cellProbAvg
            simp only [orthoQHermite_zero, mul_one]
            rw [integral_coarseCellInd hl hJ₀ α]
            field_simp [Nat.cast_ne_zero.mpr hJ₀.ne']
          rw [hc0, mul_one]
  have hsum_maj : Summable (fun m : ℕ => poissonWeight τ (m + 1) * (L_n * (J₀ : ℝ)⁻¹)) :=
    ((poissonWeight_summable τ).comp_injective Nat.succ_injective).mul_right _
  let diffTerm (m : ℕ) : ℝ :=
    poissonWeight τ (m + 1) *
      (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (r m) x y * orthoQHermite lam n (newCellRep hl hJ a) ∂μ ∂μ) -
    poissonWeight τ (m + 1) *
      (∑ a : Fin J, ∫ x in coarseCellSet hl hJ₀ α, ∫ y in coarseCellSet hl hJ a,
        mehlerKernel lam (r m) x y * orthoQHermite lam n y ∂μ ∂μ)
  have hfn : Summable (fun m : ℕ => ‖diffTerm m‖) :=
    hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs, diffTerm] using hterm_m m)
  change |∑' m : ℕ, diffTerm m| ≤ _
  rw [← Real.norm_eq_abs]
  calc ‖∑' m : ℕ, diffTerm m‖ ≤ ∑' m : ℕ, ‖diffTerm m‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' m : ℕ, poissonWeight τ (m + 1) * (L_n * (J₀ : ℝ)⁻¹) :=
        Summable.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs, diffTerm] using hterm_m m) hfn hsum_maj
    _ ≤ 1 * (L_n * (J₀ : ℝ)⁻¹) := by
        rw [tsum_mul_right]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := (poissonWeight_summable τ).tsum_eq_zero_add
        rw [poissonWeight_tsum] at h1
        linarith [poissonWeight_nonneg hτ 0]
    _ = L_n * (J₀ : ℝ)⁻¹ := one_mul _

end JointCellMarginalsAndTransport

end SixBirdsBH.Replica.Gravitational.WallChart
