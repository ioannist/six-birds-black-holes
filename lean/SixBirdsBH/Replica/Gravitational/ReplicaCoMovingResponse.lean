/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingDensity
import SixBirdsBH.Replica.Gravitational.ReplicaDiracQuotient

/-!
# Finite-Head Co-Moving Bilinear Response and Own-Denominator Quotient Limit

This module derives the exact finite-`D` identities, the `O(D^{-5/8})` scaled
cubic remainder, and the `D → ∞` own-normalized order-two response coefficient
for the positive density-deformation source at a fixed finite head:
1. Full 4-block bilinear decomposition `bilinearIntegralWithTail` retaining the
   window–window, both window–tail cross blocks, and deterministic tail–tail
   blocks of the transported kernel.
2. Exact finite-`D` identities for `A_D = A + κ⁻¹ L_D + κ⁻² Q_D` and
   `Z_D = Z + κ⁻¹ V_D`: `𝔼[L_D] = 𝔼[V_D] = 0`, `𝔼[Q_D] = σ_D² ∑ Q_{nn}`,
   `𝔼[L_D V_D] = σ_D² ∑ L_n V_n`, `𝔼[V_D²] = σ_D² ∑ V_n²`, and exact finite-`D`
   covariance `κ² Cov(A_D, Z_D) = σ_D² ∑ L_n V_n` (vanishing cubic cross term).
3. Direct reuse of `ReplicaDirac.inv_add_expansion` and
   `ReplicaDirac.norm_inv_add_remainder_le` with the deterministic `|ξ_{n,D}| ≤ D^{1/8}`
   clip to prove `‖κ² (𝔼[A_D / Z_D] - A / Z) - σ_D² ownCoeff‖ ≤ C_rem D^{-5/8}`.
4. `D → ∞` convergence to `ownReceivingQuotient A (∑ Q_{nn}) 0 (∑ L_n V_n) (∑ V_n²) Z`,
   plus the zero-coupling unit control (`A_D = Z_D ⇒ ownCoeff = 0`).
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

private lemma intervalIntegrable_sum_fun {ι : Type*} [Fintype ι] {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i : ι, f i x) volume a b := by
  have h : IntervalIntegrable (∑ i ∈ (Finset.univ : Finset ι), f i) volume a b :=
    IntervalIntegrable.sum Finset.univ fun i _ => hf i
  have heq : (∑ i ∈ (Finset.univ : Finset ι), f i) = fun x => ∑ i : ι, f i x := by
    ext x; simp [Finset.sum_apply]
  rwa [heq] at h

private lemma integral_four_split {ι : Type*} [Fintype ι] {a b : ℝ}
    {α₁ α₂ α₃ : ℂ} {f0 : ℝ → ℂ} {f1 f2 : ι → ℝ → ℂ} {f3 : ι → ι → ℝ → ℂ}
    {c1 c2 : ι → ℂ} {c3 : ι → ι → ℂ}
    (h0 : IntervalIntegrable f0 volume a b)
    (h1 : ∀ i, IntervalIntegrable (f1 i) volume a b)
    (h2 : ∀ j, IntervalIntegrable (f2 j) volume a b)
    (h3 : ∀ i j, IntervalIntegrable (f3 i j) volume a b) :
    (∫ t in a..b, f0 t + α₁ * (∑ i : ι, c1 i * f1 i t) +
        α₂ * (∑ j : ι, c2 j * f2 j t) +
        α₃ * (∑ i : ι, ∑ j : ι, c3 i j * f3 i j t)) =
      (∫ t in a..b, f0 t) +
      α₁ * (∑ i : ι, c1 i * (∫ t in a..b, f1 i t)) +
      α₂ * (∑ j : ι, c2 j * (∫ t in a..b, f2 j t)) +
      α₃ * (∑ i : ι, ∑ j : ι, c3 i j * (∫ t in a..b, f3 i j t)) := by
  have hi1 : ∀ i, IntervalIntegrable (fun t => c1 i * f1 i t) volume a b :=
    fun i => (h1 i).const_mul _
  have hi2 : ∀ j, IntervalIntegrable (fun t => c2 j * f2 j t) volume a b :=
    fun j => (h2 j).const_mul _
  have hi3 : ∀ i j, IntervalIntegrable (fun t => c3 i j * f3 i j t) volume a b :=
    fun i j => (h3 i j).const_mul _
  have hi3n : ∀ i, IntervalIntegrable (fun t => ∑ j : ι, c3 i j * f3 i j t) volume a b :=
    fun i => intervalIntegrable_sum_fun (hi3 i)
  have hs1 := (intervalIntegrable_sum_fun hi1).const_mul α₁
  have hs2 := (intervalIntegrable_sum_fun hi2).const_mul α₂
  have hs3 := (intervalIntegrable_sum_fun hi3n).const_mul α₃
  rw [intervalIntegral.integral_add ((h0.add hs1).add hs2) hs3,
    intervalIntegral.integral_add (h0.add hs1) hs2,
    intervalIntegral.integral_add h0 hs1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum fun i _ => hi1 i,
    intervalIntegral.integral_finset_sum fun j _ => hi2 j,
    intervalIntegral.integral_finset_sum fun i _ => hi3n i]
  have e1 : (∑ i : ι, ∫ t in a..b, c1 i * f1 i t) = ∑ i : ι, c1 i * ∫ t in a..b, f1 i t :=
    Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have e2 : (∑ j : ι, ∫ t in a..b, c2 j * f2 j t) = ∑ j : ι, c2 j * ∫ t in a..b, f2 j t :=
    Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  have e3 : (∑ i : ι, ∫ t in a..b, ∑ j : ι, c3 i j * f3 i j t) =
      ∑ i : ι, ∑ j : ι, c3 i j * ∫ t in a..b, f3 i j t := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ => hi3 i j]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  rw [e1, e2, e3]

/-! ### Complete 4-block bilinear observable with deterministic high-energy tail -/

/-- Full 4-block transported bilinear integral retaining window–window (`K_ww`),
both window–tail cross rows (`U_wt`, `U_tw`), and the deterministic tail–tail
block (`A_tt`). -/
def bilinearIntegralWithTail (S : FiniteHeadDensitySource) (D : ℕ) (ω : ModeDraw S.I D)
    (K_ww : ℝ → ℝ → ℂ) (U_wt U_tw : ℝ → ℂ) (A_tt : ℂ) : ℂ :=
  (S.m : ℂ) ^ 2 *
      (∫ x in (-S.a_raw)..S.a_raw,
        ∫ y in (-S.a_raw)..S.a_raw,
          K_ww x y * (S.perturbedDensity D ω x : ℂ) * (S.perturbedDensity D ω y : ℂ)) +
    (S.m : ℂ) *
      (∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * (S.perturbedDensity D ω x : ℂ)) +
    A_tt

/-- Exact 4-block bilinear decomposition of `bilinearIntegralWithTail` into base
(window–window + both window–tail cross blocks + tail–tail), linear (retaining
both window–tail cross rows), and quadratic window–window terms at scale `κ = D / m`. -/
theorem bilinearIntegralWithTail_eq_decomp (S : FiniteHeadDensitySource) (D : ℕ)
    (ω : ModeDraw S.I D)
    {K_ww : ℝ → ℝ → ℂ} {U_wt U_tw : ℝ → ℂ} {A_tt : ℂ}
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ => K_ww p.1 p.2)
      (Icc (-S.a_raw) S.a_raw ×ˢ Icc (-S.a_raw) S.a_raw))
    (hU_wt_cont : ContinuousOn U_wt (Icc (-S.a_raw) S.a_raw))
    (hU_tw_cont : ContinuousOn U_tw (Icc (-S.a_raw) S.a_raw)) :
    let A_ww : ℂ := (S.m : ℂ) ^ 2 *
      ∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw,
        K_ww x y * (S.r x : ℂ) * (S.r y : ℂ)
    let A_cross : ℂ := (S.m : ℂ) *
      ∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * (S.r x : ℂ)
    let L_row : S.I → ℂ := fun n =>
      (modeAmplitude S.W n : ℂ) *
        ((S.m : ℂ) *
            (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw,
              K_ww x y * ((S.q n x * S.r x : ℝ) : ℂ) * (S.r y : ℂ)) +
          (S.m : ℂ) *
            (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw,
              K_ww x y * (S.r x : ℂ) * ((S.q n y * S.r y : ℝ) : ℂ)) +
          (∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * ((S.q n x * S.r x : ℝ) : ℂ)))
    let Q_mat : S.I → S.I → ℂ := fun n m =>
      (modeAmplitude S.W n : ℂ) * (modeAmplitude S.W m : ℂ) *
        ∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw,
          K_ww x y * ((S.q n x * S.r x : ℝ) : ℂ) * ((S.q m y * S.r y : ℝ) : ℂ)
    bilinearIntegralWithTail S D ω K_ww U_wt U_tw A_tt =
      (A_ww + A_cross + A_tt) +
        if D < S.activeThreshold then 0
        else ((S.receivingScale D : ℝ) : ℂ)⁻¹ *
            (∑ n : S.I, L_row n * (midpointNormalVar D (ω n) : ℂ)) +
          (((S.receivingScale D : ℝ) : ℂ)⁻¹) ^ 2 *
            (∑ n : S.I, ∑ m : S.I,
              Q_mat n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ)) := by
  intro A_ww A_cross L_row Q_mat
  have hle : -S.a_raw ≤ S.a_raw := by linarith [S.ha_raw]
  unfold bilinearIntegralWithTail
  split_ifs with hlt
  · simp [FiniteHeadDensitySource.perturbedDensity_small_D S hlt, A_ww, A_cross]
  · set κinv : ℂ := ((S.receivingScale D : ℝ) : ℂ)⁻¹
    have hD1 : 1 ≤ D := le_trans S.one_le_activeThreshold (not_lt.mp hlt)
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hscale : (S.m : ℂ) * ((D : ℝ) : ℂ)⁻¹ = κinv := by
      simp only [κinv, FiniteHeadDensitySource.receivingScale]
      rw [Complex.ofReal_div, inv_div]; ring
    -- Decompose perturbedDensity into base r + D⁻¹ ∑ c_n (q_n r)
    let c : S.I → ℂ := fun n => ((modeAmplitude S.W n * midpointNormalVar D (ω n) : ℝ) : ℂ)
    let qrC : S.I → ℝ → ℂ := fun n x => ((S.q n x * S.r x : ℝ) : ℂ)
    have hrC_cont : ContinuousOn (fun x => (S.r x : ℂ)) (Icc (-S.a_raw) S.a_raw) :=
      Complex.continuous_ofReal.comp_continuousOn S.hr_cont
    have hqrC_cont : ∀ n : S.I, ContinuousOn (qrC n) (Icc (-S.a_raw) S.a_raw) :=
      fun n => Complex.continuous_ofReal.comp_continuousOn (S.hqr_cont n n.2)
    have hpert : ∀ x, (S.perturbedDensity D ω x : ℂ) =
        (S.r x : ℂ) + ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n * qrC n x := by
      intro x
      simp only [FiniteHeadDensitySource.perturbedDensity, FiniteHeadDensitySource.densityPerturbation,
        if_neg hlt, c, qrC]
      push_cast
      rw [mul_add, mul_one]
      congr 1
      calc (S.r x : ℂ) * (((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I,
              (modeAmplitude S.W n : ℂ) * (midpointNormalVar D (ω n) : ℂ) * (S.q n x : ℂ))
          = ((D : ℝ) : ℂ)⁻¹ * ((S.r x : ℂ) * ∑ n : S.I,
              (modeAmplitude S.W n : ℂ) * (midpointNormalVar D (ω n) : ℂ) * (S.q n x : ℂ)) := by ring
        _ = ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I,
              ((modeAmplitude S.W n : ℂ) * (midpointNormalVar D (ω n) : ℂ)) *
                ((S.q n x : ℂ) * (S.r x : ℂ)) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
    -- Helper: double integral of continuous product
    have hint_outer : ∀ (f g : ℝ → ℂ),
        ContinuousOn f (Icc (-S.a_raw) S.a_raw) → ContinuousOn g (Icc (-S.a_raw) S.a_raw) →
        IntervalIntegrable (fun x => ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * f x * g y)
          volume (-S.a_raw) S.a_raw := by
      intro f g hf hg
      have hjoint : ContinuousOn (fun p : ℝ × ℝ => K_ww p.1 p.2 * f p.1 * g p.2)
          (Icc (-S.a_raw) S.a_raw ×ˢ Icc (-S.a_raw) S.a_raw) :=
        (hK_cont.mul (hf.comp continuousOn_fst fun p hp => hp.1)).mul
          (hg.comp continuousOn_snd fun p hp => hp.2)
      have hcont_int : ContinuousOn (fun x => ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * f x * g y)
          (Icc (-S.a_raw) S.a_raw) := by
        have hcomp : IsCompact (Icc (-S.a_raw) S.a_raw) := isCompact_Icc
        rw [show (fun x => ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * f x * g y) =
            fun x => ∫ y in Ioc (-S.a_raw) S.a_raw, K_ww x y * f x * g y by
          ext x; exact intervalIntegral.integral_of_le hle]
        have hbd_box := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
        rcases hbd_box with ⟨B, hB⟩
        refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => max B 0) ?_ ?_ ?_ ?_
        · intro x hx
          have hslice : ContinuousOn (fun y => K_ww x y * f x * g y) (Icc (-S.a_raw) S.a_raw) :=
            hjoint.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
          exact (hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · intro x hx
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact le_trans (hB (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩) (le_max_left _ _)
        · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact hjoint.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x hx => ⟨hx, Ioc_subset_Icc_self hy⟩)
      exact hcont_int.intervalIntegrable_of_Icc hle
    have hint_inner : ∀ (x : ℝ), x ∈ Icc (-S.a_raw) S.a_raw →
        ∀ (f g : ℝ → ℂ), ContinuousOn g (Icc (-S.a_raw) S.a_raw) →
        IntervalIntegrable (fun y => K_ww x y * f x * g y) volume (-S.a_raw) S.a_raw := by
      intro x hx f g hg
      have hslice : ContinuousOn (fun y => K_ww x y * f x * g y) (Icc (-S.a_raw) S.a_raw) :=
        ((hK_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)).mul
          continuousOn_const).mul hg
      exact hslice.intervalIntegrable_of_Icc hle
    -- Expand window-tail cross integral
    have hcross_eq : (S.m : ℂ) *
        (∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * (S.perturbedDensity D ω x : ℂ)) =
        A_cross + κinv * ∑ n : S.I,
          (modeAmplitude S.W n : ℂ) *
            (∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * qrC n x) *
            (midpointNormalVar D (ω n) : ℂ) := by
      have hU_cont : ContinuousOn (fun x => U_wt x + U_tw x) (Icc (-S.a_raw) S.a_raw) :=
        hU_wt_cont.add hU_tw_cont
      have hfun : (fun x => (U_wt x + U_tw x) * (S.perturbedDensity D ω x : ℂ)) =
          fun x => (U_wt x + U_tw x) * (S.r x : ℂ) +
            ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n * ((U_wt x + U_tw x) * qrC n x) := by
        ext x; rw [hpert x, mul_add, mul_left_comm, Finset.mul_sum]
        congr 2; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hfun]
      have hi1 : IntervalIntegrable (fun x => (U_wt x + U_tw x) * (S.r x : ℂ)) volume (-S.a_raw) S.a_raw :=
        (hU_cont.mul hrC_cont).intervalIntegrable_of_Icc hle
      have hi_n : ∀ n : S.I, IntervalIntegrable (fun x => c n * ((U_wt x + U_tw x) * qrC n x))
          volume (-S.a_raw) S.a_raw :=
        fun n => ((hU_cont.mul (hqrC_cont n)).intervalIntegrable_of_Icc hle).const_mul _
      have hi_sum : IntervalIntegrable (fun x => ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I,
          c n * ((U_wt x + U_tw x) * qrC n x)) volume (-S.a_raw) S.a_raw := by
        simpa [Finset.sum_apply] using
          (IntervalIntegrable.sum Finset.univ fun n _ => hi_n n).const_mul ((D : ℝ) : ℂ)⁻¹
      rw [intervalIntegral.integral_add hi1 hi_sum,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum fun n _ => hi_n n,
        mul_add, ← mul_assoc, hscale]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      simp only [c, Complex.ofReal_mul]; ring
    -- Expand window-window double integral
    have hww_inner : ∀ x ∈ Icc (-S.a_raw) S.a_raw,
        (∫ y in (-S.a_raw)..S.a_raw,
          K_ww x y * (S.perturbedDensity D ω x : ℂ) * (S.perturbedDensity D ω y : ℂ)) =
        (∫ y in (-S.a_raw)..S.a_raw, K_ww x y * (S.r x : ℂ) * (S.r y : ℂ)) +
        ((D : ℝ) : ℂ)⁻¹ * (∑ n : S.I, c n *
          (∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * (S.r y : ℂ))) +
        ((D : ℝ) : ℂ)⁻¹ * (∑ m : S.I, c m *
          (∫ y in (-S.a_raw)..S.a_raw, K_ww x y * (S.r x : ℂ) * qrC m y)) +
        (((D : ℝ) : ℂ)⁻¹) ^ 2 * (∑ n : S.I, ∑ m : S.I, (c n * c m) *
          (∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * qrC m y)) := by
      intro x hx
      have hfun : (fun y => K_ww x y * (S.perturbedDensity D ω x : ℂ) * (S.perturbedDensity D ω y : ℂ)) =
          fun y => K_ww x y * (S.r x : ℂ) * (S.r y : ℂ) +
            ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n * (K_ww x y * qrC n x * (S.r y : ℂ)) +
            ((D : ℝ) : ℂ)⁻¹ * ∑ m : S.I, c m * (K_ww x y * (S.r x : ℂ) * qrC m y) +
            (((D : ℝ) : ℂ)⁻¹) ^ 2 * ∑ n : S.I, ∑ m : S.I, (c n * c m) * (K_ww x y * qrC n x * qrC m y) := by
        ext y
        rw [hpert x, hpert y]
        have he1 : K_ww x y * ((S.r x : ℂ) + ((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n * qrC n x) *
            ((S.r y : ℂ) + ((D : ℝ) : ℂ)⁻¹ * ∑ m : S.I, c m * qrC m y) =
            K_ww x y * (S.r x : ℂ) * (S.r y : ℂ) +
            ((D : ℝ) : ℂ)⁻¹ * ((∑ n : S.I, c n * qrC n x) * (K_ww x y * (S.r y : ℂ))) +
            ((D : ℝ) : ℂ)⁻¹ * ((K_ww x y * (S.r x : ℂ)) * (∑ m : S.I, c m * qrC m y)) +
            (((D : ℝ) : ℂ)⁻¹) ^ 2 * (K_ww x y * ((∑ n : S.I, c n * qrC n x) * (∑ m : S.I, c m * qrC m y))) := by
          ring
        rw [he1]
        congr 3
        · congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        · rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfun]
      exact integral_four_split
        (hint_inner x hx (fun t => (S.r t : ℂ)) (fun t => (S.r t : ℂ)) hrC_cont)
        (fun n => hint_inner x hx (qrC n) (fun t => (S.r t : ℂ)) hrC_cont)
        (fun m => hint_inner x hx (fun t => (S.r t : ℂ)) (qrC m) (hqrC_cont m))
        (fun n m => hint_inner x hx (qrC n) (qrC m) (hqrC_cont m))
    have hww_outer : ∫ x in (-S.a_raw)..S.a_raw,
        ∫ y in (-S.a_raw)..S.a_raw,
          K_ww x y * (S.perturbedDensity D ω x : ℂ) * (S.perturbedDensity D ω y : ℂ) =
        (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * (S.r x : ℂ) * (S.r y : ℂ)) +
        ((D : ℝ) : ℂ)⁻¹ * (∑ n : S.I, c n *
          (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * (S.r y : ℂ))) +
        ((D : ℝ) : ℂ)⁻¹ * (∑ m : S.I, c m *
          (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * (S.r x : ℂ) * qrC m y)) +
        (((D : ℝ) : ℂ)⁻¹) ^ 2 * (∑ n : S.I, ∑ m : S.I, (c n * c m) *
          (∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * qrC m y)) := by
      rw [intervalIntegral.integral_congr fun x hx =>
        hww_inner x (by rwa [Set.uIcc_of_le hle] at hx)]
      exact integral_four_split
        (hint_outer (fun t => (S.r t : ℂ)) (fun t => (S.r t : ℂ)) hrC_cont hrC_cont)
        (fun n => hint_outer (qrC n) (fun t => (S.r t : ℂ)) (hqrC_cont n) hrC_cont)
        (fun m => hint_outer (fun t => (S.r t : ℂ)) (qrC m) hrC_cont (hqrC_cont m))
        (fun n m => hint_outer (qrC n) (qrC m) (hqrC_cont n) (hqrC_cont m))
    rw [hww_outer, hcross_eq]
    have hscale2 : (S.m : ℂ) ^ 2 * (((D : ℝ) : ℂ)⁻¹) ^ 2 = κinv ^ 2 := by
      rw [← mul_pow, hscale]
    have hscale1 : (S.m : ℂ) ^ 2 * ((D : ℝ) : ℂ)⁻¹ = κinv * (S.m : ℂ) := by
      calc (S.m : ℂ) ^ 2 * ((D : ℝ) : ℂ)⁻¹ = ((S.m : ℂ) * ((D : ℝ) : ℂ)⁻¹) * (S.m : ℂ) := by ring
        _ = κinv * (S.m : ℂ) := by rw [hscale]
    have hlin_comb : κinv * (∑ n : S.I, L_row n * (midpointNormalVar D (ω n) : ℂ)) =
        (S.m : ℂ) ^ 2 * (((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n *
          ∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * (S.r y : ℂ)) +
        (S.m : ℂ) ^ 2 * (((D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, c n *
          ∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * (S.r x : ℂ) * qrC n y) +
        κinv * ∑ n : S.I, (modeAmplitude S.W n : ℂ) *
          (∫ x in (-S.a_raw)..S.a_raw, (U_wt x + U_tw x) * qrC n x) *
          (midpointNormalVar D (ω n) : ℂ) := by
      rw [← mul_assoc, ← mul_assoc, hscale1, mul_assoc, mul_assoc, ← mul_add, ← mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [L_row, c, qrC, Complex.ofReal_mul]; ring
    have hquad_comb : κinv ^ 2 * (∑ n : S.I, ∑ m : S.I,
          Q_mat n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ)) =
        (S.m : ℂ) ^ 2 * ((((D : ℝ) : ℂ)⁻¹) ^ 2 * ∑ n : S.I, ∑ m : S.I, (c n * c m) *
          ∫ x in (-S.a_raw)..S.a_raw, ∫ y in (-S.a_raw)..S.a_raw, K_ww x y * qrC n x * qrC m y) := by
      rw [← mul_assoc, hscale2]
      congr 1
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [Q_mat, c, qrC, Complex.ofReal_mul]; ring
    rw [mul_add, mul_add, mul_add]
    change A_ww + _ + _ + _ + (A_cross + _) + A_tt = _
    rw [hlin_comb, hquad_comb]
    ring

/-! ### Finite-head own-denominator response and `O(D^{-5/8})` quotient expansion -/

/-- Actual finite-head own-normalized bilinear response driven by `S : FiniteHeadDensitySource`.
Retains `A_D = A + κ⁻¹ L_D + κ⁻² Q_D` and `Z_D = Z + κ⁻¹ V_D` with the prescribed
small-`D` base convention (`D < S.activeThreshold`). -/
structure FiniteHeadOwnResponse where
  S : FiniteHeadDensitySource
  A_base : ℂ
  Z_base : ℂ
  L : S.I → ℂ
  Q : S.I → S.I → ℂ
  V : S.I → ℂ
  hZ_ne : Z_base ≠ 0

namespace FiniteHeadOwnResponse

def linearNum (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  ∑ n : R.S.I, R.L n * (midpointNormalVar D (ω n) : ℂ)

def quadNum (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  ∑ n : R.S.I, ∑ m : R.S.I,
    R.Q n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ)

def linearDen (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  ∑ n : R.S.I, R.V n * (midpointNormalVar D (ω n) : ℂ)

/-- Perturbed bilinear numerator `A_D = A + κ⁻¹ L_D + κ⁻² Q_D` (base for `D < activeThreshold`). -/
def numObs (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  R.A_base +
    if D < R.S.activeThreshold then 0
    else ((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * R.linearNum D ω +
      (((R.S.receivingScale D : ℝ) : ℂ)⁻¹) ^ 2 * R.quadNum D ω

/-- Perturbed own denominator `Z_D = Z + κ⁻¹ V_D` (base for `D < activeThreshold`). -/
def denObs (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  R.Z_base +
    if D < R.S.activeThreshold then 0
    else ((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * R.linearDen D ω

/-- Actual own-normalized ratio `A_D / Z_D` on each sample draw `ω`. -/
def ownRatio (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) : ℂ :=
  R.numObs D ω / R.denObs D ω

/-- Exact target own-normalized order-two coefficient, directly expressed via
`ReplicaDirac.ownReceivingQuotient` with zero empty-denominator mean shift `gZ = 0`:
`(∑ Q_{nn})/Z - (∑ L_n V_n)/Z² + A (∑ V_n²)/Z³`. -/
def ownCoeff (R : FiniteHeadOwnResponse) : ℂ :=
  ReplicaDirac.ownReceivingQuotient R.A_base
    (∑ n : R.S.I, R.Q n n) 0
    (∑ n : R.S.I, R.L n * R.V n)
    (∑ n : R.S.I, R.V n ^ 2) R.Z_base

lemma ownCoeff_eq (R : FiniteHeadOwnResponse) :
    R.ownCoeff =
      (∑ n : R.S.I, R.Q n n) / R.Z_base -
        (∑ n : R.S.I, R.L n * R.V n) / R.Z_base ^ 2 +
        R.A_base * (∑ n : R.S.I, R.V n ^ 2) / R.Z_base ^ 3 := by
  unfold ownCoeff ReplicaDirac.ownReceivingQuotient
  field_simp [R.hZ_ne]
  ring

/-! #### Exact finite-`D` expectation and covariance identities -/

theorem expect_linearNum_eq_zero (R : FiniteHeadOwnResponse) (D : ℕ) :
    modeExpect R.S.I D (R.linearNum D) = 0 :=
  modeExpect_linear_eq_zero R.S.I D R.L

theorem expect_linearDen_eq_zero (R : FiniteHeadOwnResponse) (D : ℕ) :
    modeExpect R.S.I D (R.linearDen D) = 0 :=
  modeExpect_linear_eq_zero R.S.I D R.V

theorem expect_quadNum_eq (R : FiniteHeadOwnResponse) (D : ℕ) :
    modeExpect R.S.I D (R.quadNum D) =
      (midpointVariance D : ℂ) * ∑ n : R.S.I, R.Q n n :=
  modeExpect_bilinear_eq R.S.I D R.Q

theorem expect_linearNum_mul_linearDen_eq (R : FiniteHeadOwnResponse) (D : ℕ) :
    modeExpect R.S.I D (fun ω => R.linearNum D ω * R.linearDen D ω) =
      (midpointVariance D : ℂ) * ∑ n : R.S.I, R.L n * R.V n := by
  have hrew : (fun ω : ModeDraw R.S.I D => R.linearNum D ω * R.linearDen D ω) =
      fun ω => ∑ n : R.S.I, ∑ m : R.S.I,
        (R.L n * R.V m) * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ) := by
    ext ω; unfold linearNum linearDen
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew, modeExpect_bilinear_eq]

theorem expect_linearDen_sq_eq (R : FiniteHeadOwnResponse) (D : ℕ) :
    modeExpect R.S.I D (fun ω => R.linearDen D ω ^ 2) =
      (midpointVariance D : ℂ) * ∑ n : R.S.I, R.V n ^ 2 := by
  have hrew : (fun ω : ModeDraw R.S.I D => R.linearDen D ω ^ 2) =
      fun ω => ∑ n : R.S.I, ∑ m : R.S.I,
        (R.V n * R.V m) * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ) := by
    ext ω; unfold linearDen
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew, modeExpect_bilinear_eq]
  congr 1; refine Finset.sum_congr rfl fun n _ => by ring

/-- Exact finite-`D` covariance `κ² (𝔼[A_D Z_D] - 𝔼[A_D] 𝔼[Z_D]) = σ_D² ∑ L_n V_n`
for every `D ≥ S.activeThreshold` (exact cubic cross-term cancellation `𝔼[Q_D V_D] = 0`). -/
theorem exact_finite_D_covariance (R : FiniteHeadOwnResponse) {D : ℕ}
    (hD : R.S.activeThreshold ≤ D) :
    (((R.S.receivingScale D : ℝ) : ℂ) ^ 2) *
        (modeExpect R.S.I D (fun ω => R.numObs D ω * R.denObs D ω) -
          modeExpect R.S.I D (R.numObs D) * modeExpect R.S.I D (R.denObs D)) =
      (midpointVariance D : ℂ) * ∑ n : R.S.I, R.L n * R.V n := by
  have hnot : ¬ (D < R.S.activeThreshold) := not_lt.mpr hD
  have hD1 : 1 ≤ D := le_trans R.S.one_le_activeThreshold hD
  have hκ_ne : ((R.S.receivingScale D : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (R.S.receivingScale_pos hD1)
  set κ : ℂ := ((R.S.receivingScale D : ℝ) : ℂ)
  have hEZ : modeExpect R.S.I D (R.denObs D) = R.Z_base := by
    have hfun : R.denObs D = fun ω => R.Z_base + κ⁻¹ * R.linearDen D ω := by
      ext ω; simp [denObs, hnot, κ]
    rw [hfun, modeExpect_add, modeExpect_const, modeExpect_const_mul,
      R.expect_linearDen_eq_zero, mul_zero, add_zero]
  have hEA : modeExpect R.S.I D (R.numObs D) =
      R.A_base + (κ⁻¹) ^ 2 * ((midpointVariance D : ℂ) * ∑ n : R.S.I, R.Q n n) := by
    have hfun : R.numObs D = fun ω => R.A_base + κ⁻¹ * R.linearNum D ω +
        (κ⁻¹) ^ 2 * R.quadNum D ω := by
      ext ω; simp [numObs, hnot, κ]; ring
    rw [hfun, modeExpect_add, modeExpect_add, modeExpect_const, modeExpect_const_mul,
      modeExpect_const_mul, R.expect_linearNum_eq_zero, R.expect_quadNum_eq, mul_zero, add_zero]
  have hQV : modeExpect R.S.I D (fun ω => R.quadNum D ω * R.linearDen D ω) = 0 := by
    have hrew : (fun ω : ModeDraw R.S.I D => R.quadNum D ω * R.linearDen D ω) =
        fun ω => ∑ n : R.S.I, ∑ m : R.S.I, ∑ k : R.S.I,
          (R.Q n m * R.V k) * (midpointNormalVar D (ω n) : ℂ) *
            (midpointNormalVar D (ω m) : ℂ) * (midpointNormalVar D (ω k) : ℂ) := by
      ext ω; unfold quadNum linearDen
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, modeExpect_trilinear_eq_zero]
  have hEAZ : modeExpect R.S.I D (fun ω => R.numObs D ω * R.denObs D ω) =
      R.A_base * R.Z_base +
        (κ⁻¹) ^ 2 * (R.Z_base * ((midpointVariance D : ℂ) * ∑ n : R.S.I, R.Q n n)) +
        (κ⁻¹) ^ 2 * ((midpointVariance D : ℂ) * ∑ n : R.S.I, R.L n * R.V n) := by
    have hfun : (fun ω => R.numObs D ω * R.denObs D ω) = fun ω =>
        R.A_base * R.Z_base +
        (κ⁻¹ * R.A_base) * R.linearDen D ω +
        (κ⁻¹ * R.Z_base) * R.linearNum D ω +
        ((κ⁻¹) ^ 2 * R.Z_base) * R.quadNum D ω +
        (κ⁻¹) ^ 2 * (R.linearNum D ω * R.linearDen D ω) +
        (κ⁻¹) ^ 3 * (R.quadNum D ω * R.linearDen D ω) := by
      ext ω; simp only [numObs, denObs, if_neg hnot]; ring
    rw [hfun, modeExpect_add, modeExpect_add, modeExpect_add, modeExpect_add, modeExpect_add,
      modeExpect_const, modeExpect_const_mul, modeExpect_const_mul, modeExpect_const_mul,
      modeExpect_const_mul, modeExpect_const_mul,
      R.expect_linearDen_eq_zero, R.expect_linearNum_eq_zero, R.expect_quadNum_eq,
      R.expect_linearNum_mul_linearDen_eq, hQV]
    ring
  rw [hEAZ, hEA, hEZ]
  field_simp [hκ_ne]
  ring

/-! #### Deterministic `D^{1/8}` bounds, denominator floor, and `O(D^{-5/8})` remainder -/

def normSumL (R : FiniteHeadOwnResponse) : ℝ := ∑ n : R.S.I, ‖R.L n‖
def normSumV (R : FiniteHeadOwnResponse) : ℝ := ∑ n : R.S.I, ‖R.V n‖
def normSumQ (R : FiniteHeadOwnResponse) : ℝ := ∑ n : R.S.I, ∑ m : R.S.I, ‖R.Q n m‖

lemma normSumL_nonneg (R : FiniteHeadOwnResponse) : 0 ≤ R.normSumL :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma normSumV_nonneg (R : FiniteHeadOwnResponse) : 0 ≤ R.normSumV :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma normSumQ_nonneg (R : FiniteHeadOwnResponse) : 0 ≤ R.normSumQ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_linearNum_le (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) :
    ‖R.linearNum D ω‖ ≤ clipThreshold D * R.normSumL := by
  unfold linearNum normSumL
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (midpointNormalVar_abs_le D (ω n)) (norm_nonneg _)

lemma norm_linearDen_le (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) :
    ‖R.linearDen D ω‖ ≤ clipThreshold D * R.normSumV := by
  unfold linearDen normSumV
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (midpointNormalVar_abs_le D (ω n)) (norm_nonneg _)

lemma norm_quadNum_le (R : FiniteHeadOwnResponse) (D : ℕ) (ω : ModeDraw R.S.I D) :
    ‖R.quadNum D ω‖ ≤ (clipThreshold D) ^ 2 * R.normSumQ := by
  unfold quadNum normSumQ
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := midpointNormalVar_abs_le D (ω n)
  have h2 := midpointNormalVar_abs_le D (ω m)
  have hc := clipThreshold_nonneg D
  calc ‖R.Q n m‖ * |midpointNormalVar D (ω n)| * |midpointNormalVar D (ω m)|
      ≤ ‖R.Q n m‖ * clipThreshold D * clipThreshold D := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) hc)
    _ = (clipThreshold D) ^ 2 * ‖R.Q n m‖ := by ring

/-- Explicit deterministic threshold `D_eff ≥ activeThreshold` ensuring
`‖κ⁻¹ V_D‖ ≤ ‖Z_base‖ / 2` everywhere on `ModeDraw S.I D`. -/
def denomThreshold (R : FiniteHeadOwnResponse) : ℕ :=
  max R.S.activeThreshold (Nat.ceil ((2 * R.S.m * R.normSumV / ‖R.Z_base‖) ^ 2))

lemma activeThreshold_le_denomThreshold (R : FiniteHeadOwnResponse) :
    R.S.activeThreshold ≤ R.denomThreshold := le_max_left _ _

lemma one_le_denomThreshold (R : FiniteHeadOwnResponse) : 1 ≤ R.denomThreshold :=
  le_trans R.S.one_le_activeThreshold R.activeThreshold_le_denomThreshold

lemma norm_scaled_linearDen_le_half (R : FiniteHeadOwnResponse) {D : ℕ}
    (hD : R.denomThreshold ≤ D) (ω : ModeDraw R.S.I D) :
    ‖((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * R.linearDen D ω‖ ≤ ‖R.Z_base‖ / 2 := by
  have hD1 : 1 ≤ D := le_trans R.one_le_denomThreshold hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hZpos : 0 < ‖R.Z_base‖ := norm_pos_iff.mpr R.hZ_ne
  have hceil : (2 * R.S.m * R.normSumV / ‖R.Z_base‖) ^ 2 ≤ (D : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hD)
  have hsqrt : 2 * R.S.m * R.normSumV / ‖R.Z_base‖ ≤ Real.sqrt (D : ℝ) := by
    rw [← Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) R.S.hm.le) R.normSumV_nonneg) hZpos.le)]
    exact Real.sqrt_le_sqrt hceil
  have hpow : (D : ℝ)⁻¹ * clipThreshold D ≤ (Real.sqrt (D : ℝ))⁻¹ := by
    have h1 : (D : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) ^ ((7 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
    have hprod : (D : ℝ) ^ ((7 : ℝ) / 8) * clipThreshold D = (D : ℝ) := by
      unfold clipThreshold; rw [← Real.rpow_add hD_pos]; norm_num
    have hpos78 : 0 < (D : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_pos_of_pos hD_pos _
    have hinv_eq : (D : ℝ)⁻¹ * clipThreshold D = ((D : ℝ) ^ ((7 : ℝ) / 8))⁻¹ := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hpos78]; linarith [hprod]
    rw [hinv_eq, Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos _) h1
  have hκ_pos : 0 < R.S.receivingScale D := R.S.receivingScale_pos hD1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
  calc (R.S.receivingScale D)⁻¹ * ‖R.linearDen D ω‖
      ≤ (R.S.receivingScale D)⁻¹ * (clipThreshold D * R.normSumV) :=
        mul_le_mul_of_nonneg_left (R.norm_linearDen_le D ω) (by positivity)
    _ = R.S.m * ((D : ℝ)⁻¹ * clipThreshold D) * R.normSumV := by
        unfold FiniteHeadDensitySource.receivingScale; rw [inv_div]; ring
    _ ≤ R.S.m * (Real.sqrt (D : ℝ))⁻¹ * R.normSumV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow R.S.hm.le) R.normSumV_nonneg
    _ ≤ ‖R.Z_base‖ / 2 := by
        have hsqpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
        have h2 : 2 * R.S.m * R.normSumV ≤ Real.sqrt (D : ℝ) * ‖R.Z_base‖ :=
          (div_le_iff₀ hZpos).mp hsqrt
        have hrew : R.S.m * (Real.sqrt (D : ℝ))⁻¹ * R.normSumV =
            (R.S.m * R.normSumV) / Real.sqrt (D : ℝ) := by ring
        rw [hrew, div_le_div_iff₀ hsqpos (by norm_num : (0 : ℝ) < 2)]
        linarith

/-- Explicit deterministic constant for the `O(D^{-5/8})` scaled remainder bound. -/
def scaledRemainderConst (R : FiniteHeadOwnResponse) : ℝ :=
  R.S.m * R.normSumQ * R.normSumV / ‖R.Z_base‖ ^ 2 +
  R.S.m * R.normSumL * R.normSumV ^ 2 / ‖R.Z_base‖ ^ 3 +
  R.S.m ^ 2 * R.normSumQ * R.normSumV ^ 2 / ‖R.Z_base‖ ^ 3 +
  2 * R.S.m * (‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
    R.normSumV ^ 3 / ‖R.Z_base‖ ^ 4

lemma scaledRemainderConst_nonneg (R : FiniteHeadOwnResponse) : 0 ≤ R.scaledRemainderConst := by
  unfold scaledRemainderConst
  have hm := R.S.hm.le
  have hL := R.normSumL_nonneg
  have hV := R.normSumV_nonneg
  have hQ := R.normSumQ_nonneg
  positivity

/-- Exact `O(D^{-5/8})` quantitative bound on the scaled finite-head own-normalized ratio
expectation minus `σ_D² * ownCoeff R`, directly reusing `ReplicaDirac.inv_add_expansion`
and `ReplicaDirac.norm_inv_add_remainder_le`. -/
theorem norm_scaled_ownRatio_sub_sigma_coeff_le (R : FiniteHeadOwnResponse) {D : ℕ}
    (hD : R.denomThreshold ≤ D) :
    ‖(((R.S.receivingScale D : ℝ) : ℂ) ^ 2) *
        (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base) -
        (midpointVariance D : ℂ) * R.ownCoeff‖ ≤
      R.scaledRemainderConst * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
  have hD_act : R.S.activeThreshold ≤ D := le_trans R.activeThreshold_le_denomThreshold hD
  have hnot : ¬ (D < R.S.activeThreshold) := not_lt.mpr hD_act
  have hD1 : 1 ≤ D := le_trans R.one_le_denomThreshold hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hκ_pos : 0 < R.S.receivingScale D := R.S.receivingScale_pos hD1
  have hZpos : 0 < ‖R.Z_base‖ := norm_pos_iff.mpr R.hZ_ne
  set κ : ℂ := ((R.S.receivingScale D : ℝ) : ℂ)
  have hκ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hκ_pos)
  -- Pointwise algebraic remainder on each draw ω via ReplicaDirac.inv_add_expansion
  let rem : ModeDraw R.S.I D → ℂ := fun ω =>
    -(κ⁻¹ * (R.quadNum D ω * R.linearDen D ω) / R.Z_base ^ 2) +
    κ⁻¹ * (R.linearNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3 +
    (κ⁻¹) ^ 2 * (R.quadNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3 -
    κ ^ 2 * (R.numObs D ω * ((κ⁻¹ * R.linearDen D ω) ^ 3 /
      (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))))
  have hpt : ∀ ω : ModeDraw R.S.I D,
      κ ^ 2 * (R.ownRatio D ω - R.A_base / R.Z_base) =
        κ * (R.linearNum D ω / R.Z_base - R.A_base * R.linearDen D ω / R.Z_base ^ 2) +
        (R.quadNum D ω / R.Z_base - R.linearNum D ω * R.linearDen D ω / R.Z_base ^ 2 +
          R.A_base * R.linearDen D ω ^ 2 / R.Z_base ^ 3) + rem ω := by
    intro ω
    set d : ℂ := κ⁻¹ * R.linearDen D ω
    have hd_half : ‖d‖ ≤ ‖R.Z_base‖ / 2 := R.norm_scaled_linearDen_le_half hD ω
    have hZd_ne : R.Z_base + d ≠ 0 := by
      intro h0
      have h1 : ‖R.Z_base‖ = ‖d‖ := by
        have : R.Z_base = -d := eq_neg_of_add_eq_zero_left h0
        rw [this, norm_neg]
      linarith
    have hinv := ReplicaDirac.inv_add_expansion R.hZ_ne hZd_ne
    have hden_eq : R.denObs D ω = R.Z_base + d := by simp [denObs, hnot, d, κ]
    have hnum_eq : R.numObs D ω =
        R.A_base + κ⁻¹ * R.linearNum D ω + (κ⁻¹) ^ 2 * R.quadNum D ω := by
      simp [numObs, hnot, κ]; ring
    have hrat : R.ownRatio D ω = R.numObs D ω * (R.Z_base + d)⁻¹ := by
      rw [ownRatio, hden_eq, div_eq_mul_inv]
    rw [hrat, hinv]
    simp only [rem, d]
    have hmain : R.numObs D ω * (R.Z_base⁻¹ - κ⁻¹ * R.linearDen D ω / R.Z_base ^ 2 +
        (κ⁻¹ * R.linearDen D ω) ^ 2 / R.Z_base ^ 3 -
        (κ⁻¹ * R.linearDen D ω) ^ 3 / (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))) =
        (R.A_base + κ⁻¹ * R.linearNum D ω + (κ⁻¹) ^ 2 * R.quadNum D ω) *
          (R.Z_base⁻¹ - κ⁻¹ * R.linearDen D ω / R.Z_base ^ 2 +
            (κ⁻¹ * R.linearDen D ω) ^ 2 / R.Z_base ^ 3) -
        R.numObs D ω * ((κ⁻¹ * R.linearDen D ω) ^ 3 /
          (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))) := by
      rw [mul_sub, hnum_eq]
    rw [hmain]
    field_simp [hκ_ne, R.hZ_ne]
    ring
  -- Take exact expectation of the pointwise expansion
  have hE_eq : κ ^ 2 * (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base) -
      (midpointVariance D : ℂ) * R.ownCoeff = modeExpect R.S.I D rem := by
    have h1 : κ ^ 2 * (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base) =
        modeExpect R.S.I D (fun ω => κ ^ 2 * (R.ownRatio D ω - R.A_base / R.Z_base)) := by
      rw [modeExpect_const_mul, modeExpect_sub, modeExpect_const]
    rw [h1, show (fun ω => κ ^ 2 * (R.ownRatio D ω - R.A_base / R.Z_base)) =
        fun ω =>
          κ * (R.linearNum D ω / R.Z_base - R.A_base * R.linearDen D ω / R.Z_base ^ 2) +
          (R.quadNum D ω / R.Z_base - R.linearNum D ω * R.linearDen D ω / R.Z_base ^ 2 +
            R.A_base * R.linearDen D ω ^ 2 / R.Z_base ^ 3) + rem ω from funext hpt]
    rw [modeExpect_add, modeExpect_add]
    have hlin0 : modeExpect R.S.I D (fun ω =>
        κ * (R.linearNum D ω / R.Z_base - R.A_base * R.linearDen D ω / R.Z_base ^ 2)) = 0 := by
      have hrew : (fun ω => κ * (R.linearNum D ω / R.Z_base - R.A_base * R.linearDen D ω / R.Z_base ^ 2)) =
          fun ω => (κ / R.Z_base) * R.linearNum D ω - (κ * R.A_base / R.Z_base ^ 2) * R.linearDen D ω := by
        ext ω; ring
      rw [hrew, modeExpect_sub, modeExpect_const_mul, modeExpect_const_mul,
        R.expect_linearNum_eq_zero, R.expect_linearDen_eq_zero]; ring
    have hquad_exp : modeExpect R.S.I D (fun ω =>
        R.quadNum D ω / R.Z_base - R.linearNum D ω * R.linearDen D ω / R.Z_base ^ 2 +
          R.A_base * R.linearDen D ω ^ 2 / R.Z_base ^ 3) =
        (midpointVariance D : ℂ) * R.ownCoeff := by
      have hrew : (fun ω => R.quadNum D ω / R.Z_base - R.linearNum D ω * R.linearDen D ω / R.Z_base ^ 2 +
            R.A_base * R.linearDen D ω ^ 2 / R.Z_base ^ 3) =
          fun ω => R.Z_base⁻¹ * R.quadNum D ω - (R.Z_base ^ 2)⁻¹ * (R.linearNum D ω * R.linearDen D ω) +
            (R.A_base / R.Z_base ^ 3) * R.linearDen D ω ^ 2 := by
        ext ω; ring
      rw [hrew, modeExpect_add, modeExpect_sub, modeExpect_const_mul, modeExpect_const_mul,
        modeExpect_const_mul, R.expect_quadNum_eq, R.expect_linearNum_mul_linearDen_eq,
        R.expect_linearDen_sq_eq, R.ownCoeff_eq]
      ring
    rw [hlin0, hquad_exp, zero_add]; ring
  rw [hE_eq]
  apply norm_modeExpect_le
  intro ω
  have hm := R.S.hm.le
  have hLnn := R.normSumL_nonneg
  have hVnn := R.normSumV_nonneg
  have hQnn := R.normSumQ_nonneg
  -- Bound each of the four terms in rem ω by C_i * D^{-5/8}
  have hM := clipThreshold_nonneg D
  have hD_m58 : (D : ℝ)⁻¹ * (clipThreshold D) ^ 3 = (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    unfold clipThreshold
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hD_pos]
    congr 1; norm_num
  have hD_m32_le : (D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 4 ≤ (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    have heq : (D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 4 = (D : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 : (D : ℝ)⁻¹ ^ 2 = (D : ℝ) ^ (-(2 : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_neg hD_pos.le]; norm_num
      have h2 : (clipThreshold D) ^ 4 = (D : ℝ) ^ ((1 : ℝ) / 2) := by
        unfold clipThreshold; rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      rw [h1, h2, ← Real.rpow_add hD_pos]; congr 1; norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD_m78_le1 : (D : ℝ)⁻¹ * clipThreshold D ≤ 1 := by
    have heq : (D : ℝ)⁻¹ * clipThreshold D = (D : ℝ) ^ (-(7 : ℝ) / 8) := by
      unfold clipThreshold; rw [← Real.rpow_neg_one, ← Real.rpow_add hD_pos]; congr 1; norm_num
    rw [heq]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num : -(7 : ℝ) / 8 ≤ 0))
      (by simp)
  have hD_m74_le1 : (D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 2 ≤ 1 := by
    have : (D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 2 = ((D : ℝ)⁻¹ * clipThreshold D) ^ 2 := by ring
    rw [this]; nlinarith [mul_nonneg (inv_nonneg.mpr hD_pos.le) hM]
  have hκinv_norm : ‖κ⁻¹‖ = R.S.m * (D : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
    unfold FiniteHeadDensitySource.receivingScale; rw [inv_div]; ring
  have hL_bd := R.norm_linearNum_le D ω
  have hV_bd := R.norm_linearDen_le D ω
  have hQ_bd := R.norm_quadNum_le D ω
  have hnum_bd : ‖R.numObs D ω‖ ≤ ‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ := by
    have hnum_eq : R.numObs D ω = R.A_base + κ⁻¹ * R.linearNum D ω + (κ⁻¹) ^ 2 * R.quadNum D ω := by
      simp [numObs, hnot, κ]; ring
    rw [hnum_eq]
    have h1 : ‖κ⁻¹ * R.linearNum D ω‖ ≤ R.S.m * R.normSumL := by
      rw [norm_mul, hκinv_norm]
      calc R.S.m * (D : ℝ)⁻¹ * ‖R.linearNum D ω‖
          ≤ R.S.m * (D : ℝ)⁻¹ * (clipThreshold D * R.normSumL) :=
            mul_le_mul_of_nonneg_left hL_bd (by positivity)
        _ = R.S.m * ((D : ℝ)⁻¹ * clipThreshold D) * R.normSumL := by ring
        _ ≤ R.S.m * 1 * R.normSumL :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_m78_le1 R.S.hm.le) R.normSumL_nonneg
        _ = R.S.m * R.normSumL := by ring
    have h2 : ‖(κ⁻¹) ^ 2 * R.quadNum D ω‖ ≤ R.S.m ^ 2 * R.normSumQ := by
      rw [norm_mul, norm_pow, hκinv_norm]
      calc (R.S.m * (D : ℝ)⁻¹) ^ 2 * ‖R.quadNum D ω‖
          ≤ (R.S.m * (D : ℝ)⁻¹) ^ 2 * ((clipThreshold D) ^ 2 * R.normSumQ) :=
            mul_le_mul_of_nonneg_left hQ_bd (by positivity)
        _ = R.S.m ^ 2 * ((D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 2) * R.normSumQ := by ring
        _ ≤ R.S.m ^ 2 * 1 * R.normSumQ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_m74_le1 (by positivity)) R.normSumQ_nonneg
        _ = R.S.m ^ 2 * R.normSumQ := by ring
    linarith [norm_add_le (R.A_base + κ⁻¹ * R.linearNum D ω) ((κ⁻¹) ^ 2 * R.quadNum D ω),
      norm_add_le R.A_base (κ⁻¹ * R.linearNum D ω)]
  have ht1 : ‖-(κ⁻¹ * (R.quadNum D ω * R.linearDen D ω) / R.Z_base ^ 2)‖ ≤
      (R.S.m * R.normSumQ * R.normSumV / ‖R.Z_base‖ ^ 2) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, hκinv_norm]
    have hnum : R.S.m * (D : ℝ)⁻¹ * (‖R.quadNum D ω‖ * ‖R.linearDen D ω‖) ≤
        R.S.m * R.normSumQ * R.normSumV * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
      calc R.S.m * (D : ℝ)⁻¹ * (‖R.quadNum D ω‖ * ‖R.linearDen D ω‖)
          ≤ R.S.m * (D : ℝ)⁻¹ * (((clipThreshold D) ^ 2 * R.normSumQ) * (clipThreshold D * R.normSumV)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hQ_bd hV_bd (norm_nonneg _) (by positivity)) (by positivity)
        _ = R.S.m * R.normSumQ * R.normSumV * ((D : ℝ)⁻¹ * (clipThreshold D) ^ 3) := by ring
        _ = R.S.m * R.normSumQ * R.normSumV * (D : ℝ) ^ (-(5 : ℝ) / 8) := by rw [hD_m58]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have ht2 : ‖κ⁻¹ * (R.linearNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3‖ ≤
      (R.S.m * R.normSumL * R.normSumV ^ 2 / ‖R.Z_base‖ ^ 3) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hκinv_norm]
    have hnum : R.S.m * (D : ℝ)⁻¹ * (‖R.linearNum D ω‖ * ‖R.linearDen D ω‖ ^ 2) ≤
        R.S.m * R.normSumL * R.normSumV ^ 2 * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
      calc R.S.m * (D : ℝ)⁻¹ * (‖R.linearNum D ω‖ * ‖R.linearDen D ω‖ ^ 2)
          ≤ R.S.m * (D : ℝ)⁻¹ * ((clipThreshold D * R.normSumL) * (clipThreshold D * R.normSumV) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hL_bd (pow_le_pow_left₀ (norm_nonneg _) hV_bd 2) (by positivity) (by positivity))
              (by positivity)
        _ = R.S.m * R.normSumL * R.normSumV ^ 2 * ((D : ℝ)⁻¹ * (clipThreshold D) ^ 3) := by ring
        _ = R.S.m * R.normSumL * R.normSumV ^ 2 * (D : ℝ) ^ (-(5 : ℝ) / 8) := by rw [hD_m58]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have ht3 : ‖(κ⁻¹) ^ 2 * (R.quadNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3‖ ≤
      (R.S.m ^ 2 * R.normSumQ * R.normSumV ^ 2 / ‖R.Z_base‖ ^ 3) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hκinv_norm]
    have hnum : (R.S.m * (D : ℝ)⁻¹) ^ 2 * (‖R.quadNum D ω‖ * ‖R.linearDen D ω‖ ^ 2) ≤
        R.S.m ^ 2 * R.normSumQ * R.normSumV ^ 2 * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
      calc (R.S.m * (D : ℝ)⁻¹) ^ 2 * (‖R.quadNum D ω‖ * ‖R.linearDen D ω‖ ^ 2)
          ≤ (R.S.m * (D : ℝ)⁻¹) ^ 2 *
              (((clipThreshold D) ^ 2 * R.normSumQ) * (clipThreshold D * R.normSumV) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hQ_bd (pow_le_pow_left₀ (norm_nonneg _) hV_bd 2) (by positivity) (by positivity))
              (by positivity)
        _ = R.S.m ^ 2 * R.normSumQ * R.normSumV ^ 2 * ((D : ℝ)⁻¹ ^ 2 * (clipThreshold D) ^ 4) := by ring
        _ ≤ R.S.m ^ 2 * R.normSumQ * R.normSumV ^ 2 * (D : ℝ) ^ (-(5 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_left hD_m32_le (mul_nonneg (mul_nonneg (by positivity) R.normSumQ_nonneg) (by positivity))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have ht4 : ‖κ ^ 2 * (R.numObs D ω * ((κ⁻¹ * R.linearDen D ω) ^ 3 /
        (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))))‖ ≤
      (2 * R.S.m * (‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
        R.normSumV ^ 3 / ‖R.Z_base‖ ^ 4) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
    have hcub := ReplicaDirac.norm_inv_add_remainder_le hZpos (R.norm_scaled_linearDen_le_half hD ω)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
    have hd_cub : ‖κ⁻¹ * R.linearDen D ω‖ ^ 3 ≤
        (R.S.m * (D : ℝ)⁻¹ * clipThreshold D * R.normSumV) ^ 3 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul, hκinv_norm]
      calc R.S.m * (D : ℝ)⁻¹ * ‖R.linearDen D ω‖
          ≤ R.S.m * (D : ℝ)⁻¹ * (clipThreshold D * R.normSumV) :=
            mul_le_mul_of_nonneg_left hV_bd (by positivity)
        _ = R.S.m * (D : ℝ)⁻¹ * clipThreshold D * R.normSumV := by ring
    have hκ_mul : (R.S.receivingScale D) ^ 2 *
        (2 * (R.S.m * (D : ℝ)⁻¹ * clipThreshold D * R.normSumV) ^ 3 / ‖R.Z_base‖ ^ 4) =
        (2 * R.S.m * R.normSumV ^ 3 / ‖R.Z_base‖ ^ 4) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
      unfold FiniteHeadDensitySource.receivingScale
      have hm_ne : R.S.m ≠ 0 := ne_of_gt R.S.hm
      have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
      rw [← hD_m58]
      field_simp [hm_ne, hD_ne]
    calc (R.S.receivingScale D) ^ 2 *
          (‖R.numObs D ω‖ * ‖(κ⁻¹ * R.linearDen D ω) ^ 3 /
            (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))‖)
        ≤ (R.S.receivingScale D) ^ 2 *
          ((‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
            (2 * ‖κ⁻¹ * R.linearDen D ω‖ ^ 3 / ‖R.Z_base‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnum_bd hcub.2 (norm_nonneg _)
              (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg R.S.hm.le R.normSumL_nonneg))
                (mul_nonneg (by positivity) R.normSumQ_nonneg)))
            (by positivity)
      _ ≤ (R.S.receivingScale D) ^ 2 *
          ((‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
            (2 * (R.S.m * (D : ℝ)⁻¹ * clipThreshold D * R.normSumV) ^ 3 / ‖R.Z_base‖ ^ 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _
            (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg R.S.hm.le R.normSumL_nonneg))
              (mul_nonneg (by positivity) R.normSumQ_nonneg))
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_cub (by norm_num)) (by positivity)
      _ = (‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
          ((R.S.receivingScale D) ^ 2 *
            (2 * (R.S.m * (D : ℝ)⁻¹ * clipThreshold D * R.normSumV) ^ 3 / ‖R.Z_base‖ ^ 4)) := by ring
      _ = (2 * R.S.m * (‖R.A_base‖ + R.S.m * R.normSumL + R.S.m ^ 2 * R.normSumQ) *
            R.normSumV ^ 3 / ‖R.Z_base‖ ^ 4) * (D : ℝ) ^ (-(5 : ℝ) / 8) := by
          rw [hκ_mul]; ring
  have hrem_tri : ‖rem ω‖ ≤
      ‖-(κ⁻¹ * (R.quadNum D ω * R.linearDen D ω) / R.Z_base ^ 2)‖ +
      ‖κ⁻¹ * (R.linearNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3‖ +
      ‖(κ⁻¹) ^ 2 * (R.quadNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3‖ +
      ‖κ ^ 2 * (R.numObs D ω * ((κ⁻¹ * R.linearDen D ω) ^ 3 /
        (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))))‖ := by
    dsimp only [rem]
    set a1 := -(κ⁻¹ * (R.quadNum D ω * R.linearDen D ω) / R.Z_base ^ 2)
    set a2 := κ⁻¹ * (R.linearNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3
    set a3 := (κ⁻¹) ^ 2 * (R.quadNum D ω * R.linearDen D ω ^ 2) / R.Z_base ^ 3
    set a4 := κ ^ 2 * (R.numObs D ω * ((κ⁻¹ * R.linearDen D ω) ^ 3 /
      (R.Z_base ^ 3 * (R.Z_base + κ⁻¹ * R.linearDen D ω))))
    linarith [norm_sub_le (a1 + a2 + a3) a4, norm_add_le (a1 + a2) a3, norm_add_le a1 a2]
  unfold scaledRemainderConst
  linarith

/-- Terminal single-factor `D → ∞` own-normalized second-order response theorem:
`lim_{D → ∞} κ(D)² (𝔼[A_D / Z_D] - A / Z) = (∑ Q_{nn})/Z - (∑ L_n V_n)/Z² + A (∑ V_n²)/Z³`. -/
theorem finiteHead_ownRatio_tendsto (R : FiniteHeadOwnResponse) :
    Tendsto (fun D : ℕ =>
        (((R.S.receivingScale D : ℝ) : ℂ) ^ 2) *
          (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base))
      atTop (𝓝 R.ownCoeff) := by
  have hmain : Tendsto (fun D : ℕ => (midpointVariance D : ℂ) * R.ownCoeff) atTop (𝓝 R.ownCoeff) := by
    have hvar : Tendsto (fun D : ℕ => (midpointVariance D : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto 1).comp midpointVariance_tendsto_one
    simpa using hvar.mul_const R.ownCoeff
  have herr_zero : Tendsto (fun D : ℕ => R.scaledRemainderConst * (D : ℝ) ^ (-(5 : ℝ) / 8))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(5 : ℝ) / 8)) atTop (𝓝 0) := by
      simpa [show -(5 / 8 : ℝ) = -(5 : ℝ) / 8 by ring] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp tendsto_natCast_atTop_atTop
    simpa using hrpow.const_mul R.scaledRemainderConst
  have hdiff_zero : Tendsto (fun D : ℕ =>
      (((R.S.receivingScale D : ℝ) : ℂ) ^ 2) *
        (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base) -
        (midpointVariance D : ℂ) * R.ownCoeff) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [eventually_ge_atTop R.denomThreshold] with D hD
    exact R.norm_scaled_ownRatio_sub_sigma_coeff_le hD
  have hadd := hdiff_zero.add hmain
  simpa using hadd

/-- Zero-coupling unit control: when `A_D = Z_D` (`A_base = Z_base`, `L = V`, `Q = 0`),
the own-normalized ratio is identically `1` on every draw for `D ≥ denomThreshold`,
its scaled mean shift is identically `0`, and `ownCoeff = 0`. -/
theorem finiteHead_ownRatio_unit_control (R : FiniteHeadOwnResponse)
    (hA : R.A_base = R.Z_base) (hL : R.L = R.V) (hQ : R.Q = 0) :
    (∀ D, R.denomThreshold ≤ D → ∀ ω, R.ownRatio D ω = 1) ∧
      R.ownCoeff = 0 := by
  constructor
  · intro D hD ω
    have hnot : ¬ (D < R.S.activeThreshold) :=
      not_lt.mpr (le_trans R.activeThreshold_le_denomThreshold hD)
    have hZpos : 0 < ‖R.Z_base‖ := norm_pos_iff.mpr R.hZ_ne
    have hden_ne : R.denObs D ω ≠ 0 := by
      simp only [denObs, if_neg hnot]
      intro h0
      have h1 : ‖R.Z_base‖ = ‖((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * R.linearDen D ω‖ := by
        have := eq_neg_of_add_eq_zero_left h0; rw [this, norm_neg]
      linarith [R.norm_scaled_linearDen_le_half hD ω]
    have hnum_eq : R.numObs D ω = R.denObs D ω := by
      simp [numObs, denObs, hnot, hA, hL, hQ, linearNum, linearDen, quadNum]
    rw [ownRatio, hnum_eq, div_self hden_ne]
  · rw [R.ownCoeff_eq, hA, hL, hQ]
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div, zero_sub]
    have hsq : (∑ n : R.S.I, R.V n * R.V n) = ∑ n : R.S.I, R.V n ^ 2 :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsq]
    field_simp [R.hZ_ne]
    ring

end FiniteHeadOwnResponse

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
