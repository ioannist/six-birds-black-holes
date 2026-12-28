import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact-Cube Joint Laplace to Bounded-Continuous Convergence

Establishes that convergence of finite joint Laplace transforms at all nonnegative integer
multi-indices `k : Fin m → ℕ` for a sequence of nonnegative `ℝ^m`-valued random vectors
implies convergence of expectations `∫ F(X_n) ∂μ_n → ∫ F(Y) ∂μ` for every bounded continuous
test `F : (Fin m → ℝ) → ℝ`.

The proof works in any finite dimension `m : ℕ` without tightness or general point-process
machinery:
1. Compactify `[0, ∞)^m` into `Cube m := Fin m → Set.Icc (0 : ℝ) 1` via `toCube y i = exp(-y i)`.
2. The `ℝ`-linear span of cube monomials `∏ i, (u i) ^ (k i)` is a point-separating subalgebra
   of `C(Cube m, ℝ)`; Stone–Weierstrass lifts convergence from nonnegative-integer joint Laplace
   transforms to all continuous functions on `Cube m`.
3. The boundary singularity of `-log` at `∂(Cube m)` is paid explicitly by the polynomial cutoff
   `cutoff k u = 1 - (1 - ∏ i, u i) ^ k`, whose complement vanishes in the limit as `k → ∞` by
   dominated convergence since `∏ i, exp(-Y i) > 0` pointwise.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketNative

open MeasureTheory Set Filter Real
open scoped ENNReal Topology BigOperators

set_option maxHeartbeats 1000000

/-! ### Section 1: Compact Cube, Monomial Subalgebra, and Stone–Weierstrass Lift -/

/-- The compact `m`-dimensional unit cube `[0, 1]^m`. -/
abbrev Cube (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 1

/-- Coordinate projection `u ↦ u_i` as a continuous real-valued function on `Cube m`. -/
def cubeCoord {m : ℕ} (i : Fin m) : C(Cube m, ℝ) :=
  ⟨fun u => (u i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

/-- Monomial `u ↦ ∏ i, (u_i) ^ (k_i)` as a continuous real-valued function on `Cube m`. -/
def cubeMonomial {m : ℕ} (k : Fin m → ℕ) : C(Cube m, ℝ) :=
  ⟨fun u => ∏ i : Fin m, (u i : ℝ) ^ (k i),
    continuous_finset_prod _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).pow (k i)⟩

@[simp]
theorem cubeMonomial_apply {m : ℕ} (k : Fin m → ℕ) (u : Cube m) :
    cubeMonomial k u = ∏ i : Fin m, (u i : ℝ) ^ (k i) := rfl

theorem cubeMonomial_zero (m : ℕ) : cubeMonomial (0 : Fin m → ℕ) = 1 := by
  ext u; simp [cubeMonomial]

theorem cubeMonomial_add {m : ℕ} (k₁ k₂ : Fin m → ℕ) :
    cubeMonomial (k₁ + k₂) = cubeMonomial k₁ * cubeMonomial k₂ := by
  ext u
  simp only [cubeMonomial, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib]

theorem cubeCoord_eq_monomial {m : ℕ} (i : Fin m) :
    cubeCoord i = cubeMonomial (Pi.single i 1) := by
  ext u
  simp only [cubeCoord, cubeMonomial, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The subalgebra of real polynomial functions on `Cube m`, defined directly as the `ℝ`-linear
span of `cubeMonomial k` so linearity and Stone–Weierstrass act directly on monomials. -/
def cubePolySubalgebra (m : ℕ) : Subalgebra ℝ C(Cube m, ℝ) where
  carrier := (Submodule.span ℝ (Set.range (cubeMonomial (m := m))) : Set C(Cube m, ℝ))
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  one_mem' := by
    change (1 : C(Cube m, ℝ)) ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m)))
    rw [← cubeMonomial_zero m]
    exact Submodule.subset_span ⟨0, rfl⟩
  mul_mem' := by
    intro f g hf hg
    change f * g ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m)))
    refine Submodule.span_induction
      (p := fun f _ => f * g ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k₁, rfl⟩
      refine Submodule.span_induction
        (p := fun g _ => cubeMonomial k₁ * g ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨k₂, rfl⟩
        rw [← cubeMonomial_add]
        exact Submodule.subset_span ⟨k₁ + k₂, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    · simp
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  algebraMap_mem' := fun r => by
    change algebraMap ℝ C(Cube m, ℝ) r ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m)))
    have h1 : (1 : C(Cube m, ℝ)) ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))) := by
      rw [← cubeMonomial_zero m]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1

theorem cubePolySubalgebra_separatesPoints (m : ℕ) :
    (cubePolySubalgebra m).SeparatesPoints := by
  intro u v huv
  have hne : ∃ i : Fin m, u i ≠ v i := by
    by_contra hall; push_neg at hall; exact huv (funext hall)
  obtain ⟨i, hi⟩ := hne
  refine ⟨cubeCoord i, ⟨cubeCoord i, ?_, rfl⟩, ?_⟩
  · change cubeCoord i ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m)))
    rw [cubeCoord_eq_monomial i]
    exact Submodule.subset_span ⟨Pi.single i 1, rfl⟩
  · intro heq; exact hi (Subtype.ext heq)

/-- Compactification map `[0, ∞)^m → Cube m` via `y ↦ (exp(-max 0 (y i)))_i`. -/
def toCube {m : ℕ} (y : Fin m → ℝ) : Cube m :=
  fun i => ⟨Real.exp (-max 0 (y i)),
    (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 (y i)))⟩

theorem toCube_continuous (m : ℕ) : Continuous (toCube (m := m)) :=
  continuous_pi fun i =>
    Continuous.subtype_mk
      (Real.continuous_exp.comp (continuous_const.max (continuous_apply i)).neg) _

theorem toCube_apply_of_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) (i : Fin m) :
    (toCube y i : ℝ) = Real.exp (-y i) := by
  simp [toCube, max_eq_right (hy i)]

theorem cubeMonomial_toCube_of_nonneg {m : ℕ} (k : Fin m → ℕ) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    cubeMonomial k (toCube y) = Real.exp (-∑ i : Fin m, (k i : ℝ) * y i) := by
  rw [cubeMonomial_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toCube_apply_of_nonneg hy i, ← Real.exp_nat_mul]
  congr 1; ring

private theorem integrable_comp_cube {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {Z : α → Fin m → ℝ} (hZ : Measurable Z)
    (G : C(Cube m, ℝ)) :
    Integrable (fun a => G (toCube (Z a))) ν := by
  have hcomp : IsCompact (Set.univ : Set (Cube m)) := isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn G.continuous.continuousOn
  refine Integrable.of_bound (G.continuous.measurable.comp ((toCube_continuous m).measurable.comp hZ)).aestronglyMeasurable C ?_
  exact ae_of_all _ fun a => hC (toCube (Z a)) (Set.mem_univ _)

/-- Stone–Weierstrass lift on `Cube m`: convergence of expectations on all monomials `cubeMonomial k`
implies convergence on every continuous function `G : C(Cube m, ℝ)`. -/
theorem cube_continuous_tendsto_of_monomials {m : ℕ}
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μn : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Xn : ∀ n, α n → Fin m → ℝ) (hXn_meas : ∀ n, Measurable (Xn n))
    {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    (Y : β → Fin m → ℝ) (hY_meas : Measurable Y)
    (hmono : ∀ k : Fin m → ℕ,
      Tendsto (fun n => ∫ a, cubeMonomial k (toCube (Xn n a)) ∂μn n) atTop
        (𝓝 (∫ b, cubeMonomial k (toCube (Y b)) ∂μ)))
    (G : C(Cube m, ℝ)) :
    Tendsto (fun n => ∫ a, G (toCube (Xn n a)) ∂μn n) atTop
      (𝓝 (∫ b, G (toCube (Y b)) ∂μ)) := by
  -- Step 1: Convergence on the polynomial subalgebra by linear-span induction
  have hpoly : ∀ P ∈ cubePolySubalgebra m,
      Tendsto (fun n => ∫ a, P (toCube (Xn n a)) ∂μn n) atTop
        (𝓝 (∫ b, P (toCube (Y b)) ∂μ)) := by
    intro P hP
    refine Submodule.span_induction
      (p := fun (P : C(Cube m, ℝ)) _ =>
        Tendsto (fun n => ∫ a, P (toCube (Xn n a)) ∂μn n) atTop
          (𝓝 (∫ b, P (toCube (Y b)) ∂μ)))
      ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩; exact hmono k
    · simp only [ContinuousMap.zero_apply, integral_zero]; exact tendsto_const_nhds
    · intro f g _ _ hf hg
      have hfn : ∀ n, (∫ a, (f + g) (toCube (Xn n a)) ∂μn n) =
          (∫ a, f (toCube (Xn n a)) ∂μn n) + (∫ a, g (toCube (Xn n a)) ∂μn n) := fun n =>
        integral_add (integrable_comp_cube (μn n) (hXn_meas n) f)
          (integrable_comp_cube (μn n) (hXn_meas n) g)
      have hfl : (∫ b, (f + g) (toCube (Y b)) ∂μ) =
          (∫ b, f (toCube (Y b)) ∂μ) + (∫ b, g (toCube (Y b)) ∂μ) :=
        integral_add (integrable_comp_cube μ hY_meas f) (integrable_comp_cube μ hY_meas g)
      simp_rw [hfn, hfl]
      exact hf.add hg
    · intro c f _ hf
      have hfn : ∀ n, (∫ a, (c • f) (toCube (Xn n a)) ∂μn n) =
          c * ∫ a, f (toCube (Xn n a)) ∂μn n := fun n => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      have hfl : (∫ b, (c • f) (toCube (Y b)) ∂μ) = c * ∫ b, f (toCube (Y b)) ∂μ := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      simp_rw [hfn, hfl]
      exact hf.const_mul c
  -- Step 2: Uniform approximation by Stone–Weierstrass on the compact cube
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨⟨P, hP⟩, hPG⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (cubePolySubalgebra m) (cubePolySubalgebra_separatesPoints m) G (ε / 3) (by linarith)
  have hP_lim := Metric.tendsto_atTop.mp (hpoly P hP) (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := hP_lim
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_n : |(∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ a, P (toCube (Xn n a)) ∂μn n)| ≤ ε / 3 := by
    rw [← integral_sub (integrable_comp_cube (μn n) (hXn_meas n) G)
      (integrable_comp_cube (μn n) (hXn_meas n) P), ← Real.norm_eq_abs]
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μn n) (C := ε / 3)
      (ae_of_all _ fun a => by
        have hle := ContinuousMap.norm_coe_le_norm (P - G) (toCube (Xn n a))
        rw [ContinuousMap.sub_apply, norm_sub_rev] at hle
        exact hle.trans hPG.le)
    simpa [Measure.real, measure_univ] using h1
  have hdiff_l : |(∫ b, P (toCube (Y b)) ∂μ) - (∫ b, G (toCube (Y b)) ∂μ)| ≤ ε / 3 := by
    rw [← integral_sub (integrable_comp_cube μ hY_meas P) (integrable_comp_cube μ hY_meas G),
      ← Real.norm_eq_abs]
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (C := ε / 3)
      (ae_of_all _ fun b => (ContinuousMap.norm_coe_le_norm (P - G) (toCube (Y b))).trans hPG.le)
    simpa [Measure.real, measure_univ] using h1
  have hPn : |(∫ a, P (toCube (Xn n a)) ∂μn n) - (∫ b, P (toCube (Y b)) ∂μ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  rw [Real.dist_eq]
  calc |(∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ b, G (toCube (Y b)) ∂μ)|
      = |((∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ a, P (toCube (Xn n a)) ∂μn n)) +
          (((∫ a, P (toCube (Xn n a)) ∂μn n) - (∫ b, P (toCube (Y b)) ∂μ)) +
            ((∫ b, P (toCube (Y b)) ∂μ) - (∫ b, G (toCube (Y b)) ∂μ)))| := by ring_nf
    _ ≤ |(∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ a, P (toCube (Xn n a)) ∂μn n)| +
          (|(∫ a, P (toCube (Xn n a)) ∂μn n) - (∫ b, P (toCube (Y b)) ∂μ)| +
            |(∫ b, P (toCube (Y b)) ∂μ) - (∫ b, G (toCube (Y b)) ∂μ)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-! ### Section 2: Polynomial Boundary Cutoff and Joint Bounded-Continuous Weak Limit -/

/-- Polynomial boundary cutoff `c_k(u) = 1 - (1 - ∏_i u_i)^k` vanishing on `∂(Cube m)`. -/
def cubeCutoff {m : ℕ} (k : ℕ) : C(Cube m, ℝ) :=
  ⟨fun u => 1 - (1 - ∏ i : Fin m, (u i : ℝ)) ^ k,
    continuous_const.sub ((continuous_const.sub
      (continuous_finset_prod _ fun i _ => continuous_subtype_val.comp (continuous_apply i))).pow k)⟩

/-- Complementary boundary-mass weight `1 - c_k(u) = (1 - ∏_i u_i)^k`. -/
def cubeBoundaryGap {m : ℕ} (k : ℕ) : C(Cube m, ℝ) :=
  ⟨fun u => (1 - ∏ i : Fin m, (u i : ℝ)) ^ k,
    (continuous_const.sub
      (continuous_finset_prod _ fun i _ => continuous_subtype_val.comp (continuous_apply i))).pow k⟩

theorem cubeCutoff_range {m : ℕ} (k : ℕ) (u : Cube m) :
    0 ≤ cubeCutoff k u ∧ cubeCutoff k u ≤ 1 := by
  have hp0 : 0 ≤ ∏ i : Fin m, (u i : ℝ) := Finset.prod_nonneg fun i _ => (u i).2.1
  have hp1 : ∏ i : Fin m, (u i : ℝ) ≤ 1 :=
    Finset.prod_le_one (fun i _ => (u i).2.1) (fun i _ => (u i).2.2)
  have h1 : 0 ≤ (1 - ∏ i : Fin m, (u i : ℝ)) ^ k := pow_nonneg (by linarith) k
  have h2 : (1 - ∏ i : Fin m, (u i : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by dsimp [cubeCutoff]; linarith, by dsimp [cubeCutoff]; linarith⟩

theorem cubeBoundaryGap_nonneg {m : ℕ} (k : ℕ) (u : Cube m) : 0 ≤ cubeBoundaryGap k u := by
  have hp1 : ∏ i : Fin m, (u i : ℝ) ≤ 1 :=
    Finset.prod_le_one (fun i _ => (u i).2.1) (fun i _ => (u i).2.2)
  exact pow_nonneg (by linarith) k

theorem cubeBoundaryGap_le_one {m : ℕ} (k : ℕ) (u : Cube m) : cubeBoundaryGap k u ≤ 1 := by
  have hp0 : 0 ≤ ∏ i : Fin m, (u i : ℝ) := Finset.prod_nonneg fun i _ => (u i).2.1
  have hp1 : ∏ i : Fin m, (u i : ℝ) ≤ 1 :=
    Finset.prod_le_one (fun i _ => (u i).2.1) (fun i _ => (u i).2.2)
  exact pow_le_one₀ (by linarith) (by linarith)

/-- Continuous extension to `Cube m` of `c_k(u) * F(-log u_1, ..., -log u_m)`, set to `0` on
the boundary `{u | ∃ i, u_i = 0}` where `c_k(u) = 0`. -/
def cutTest {m : ℕ} (F : (Fin m → ℝ) → ℝ) (hF_cont : Continuous F)
    {B : ℝ} (hF_bd : ∀ y, |F y| ≤ B) (k : ℕ) : C(Cube m, ℝ) :=
  ⟨fun u => if ∀ i : Fin m, 0 < (u i : ℝ) then
      cubeCutoff k u * F (fun i => -Real.log (u i : ℝ)) else 0, by
    rw [continuous_iff_continuousAt]
    intro u₀
    by_cases hpos : ∀ i : Fin m, 0 < (u₀ i : ℝ)
    · -- Interior point: open neighborhood where all coordinates stay strictly positive
      have hopen : IsOpen {u : Cube m | ∀ i : Fin m, 0 < (u i : ℝ)} := by
        have heq : {u : Cube m | ∀ i : Fin m, 0 < (u i : ℝ)} =
            ⋂ i : Fin m, {u : Cube m | 0 < (u i : ℝ)} := by ext u; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply i))
      have hev : (fun u : Cube m => if ∀ i : Fin m, 0 < (u i : ℝ) then
          cubeCutoff k u * F (fun i => -Real.log (u i : ℝ)) else 0) =ᶠ[𝓝 u₀]
          fun u => cubeCutoff k u * F (fun i => -Real.log (u i : ℝ)) := by
        filter_upwards [hopen.mem_nhds hpos] with u hu
        rw [if_pos hu]
      refine ContinuousAt.congr ?_ hev.symm
      have hlog : ContinuousAt (fun u : Cube m => fun i : Fin m => -Real.log (u i : ℝ)) u₀ := by
        rw [continuousAt_pi]
        intro i
        have hc1 : ContinuousAt (fun u : Cube m => (u i : ℝ)) u₀ :=
          (continuous_subtype_val.comp (continuous_apply i)).continuousAt
        exact (ContinuousAt.comp (g := Real.log) (f := fun u : Cube m => (u i : ℝ))
          (Real.continuousAt_log (hpos i).ne') hc1).neg
      exact (cubeCutoff k).continuous.continuousAt.mul (hF_cont.continuousAt.comp hlog)
    · -- Boundary point: `∏ i, u₀ i = 0`, so `cubeCutoff k u₀ = 0`, squeezing `|cutTest u| ≤ |B| * cubeCutoff k u`
      push_neg at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hu₀_zero : (u₀ i₀ : ℝ) = 0 := le_antisymm hi₀ (u₀ i₀).2.1
      have hprod₀ : (∏ i : Fin m, (u₀ i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hu₀_zero
      have hcut₀ : cubeCutoff k u₀ = 0 := by simp [cubeCutoff, hprod₀]
      have hval₀ : (if ∀ i : Fin m, 0 < (u₀ i : ℝ) then
          cubeCutoff k u₀ * F (fun i => -Real.log (u₀ i : ℝ)) else 0) = 0 := by
        rw [if_neg (by intro h; linarith [h i₀])]
      have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hF_bd 0)
      have hlim_bd : Tendsto (fun u : Cube m => cubeCutoff k u * B) (𝓝 u₀) (𝓝 0) := by
        have h := ((cubeCutoff k).continuous.mul (continuous_const (y := B))).tendsto u₀
        simpa [hcut₀] using h
      rw [ContinuousAt, hval₀]
      refine squeeze_zero_norm (a := fun u : Cube m => cubeCutoff k u * B) (fun u => ?_) hlim_bd
      split_ifs with hu
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cubeCutoff_range k u).1]
        exact mul_le_mul_of_nonneg_left (hF_bd _) (cubeCutoff_range k u).1
      · rw [norm_zero]
        exact mul_nonneg (cubeCutoff_range k u).1 hB0⟩

theorem cutTest_toCube_of_nonneg {m : ℕ} (F : (Fin m → ℝ) → ℝ) (hF_cont : Continuous F)
    {B : ℝ} (hF_bd : ∀ y, |F y| ≤ B) (k : ℕ) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    cutTest F hF_cont hF_bd k (toCube y) = cubeCutoff k (toCube y) * F y := by
  have hpos : ∀ i : Fin m, 0 < (toCube y i : ℝ) := fun i => by
    rw [toCube_apply_of_nonneg hy i]; exact Real.exp_pos _
  simp only [cutTest, ContinuousMap.coe_mk, if_pos hpos]
  congr 2
  funext i
  rw [toCube_apply_of_nonneg hy i, Real.log_exp, neg_neg]

theorem abs_sub_cutTest_le {m : ℕ} (F : (Fin m → ℝ) → ℝ) (hF_cont : Continuous F)
    {B : ℝ} (hF_bd : ∀ y, |F y| ≤ B) (k : ℕ) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    |F y - cutTest F hF_cont hF_bd k (toCube y)| ≤ B * cubeBoundaryGap k (toCube y) := by
  rw [cutTest_toCube_of_nonneg F hF_cont hF_bd k hy]
  have hsub : F y - cubeCutoff k (toCube y) * F y = cubeBoundaryGap k (toCube y) * F y := by
    simp only [cubeCutoff, cubeBoundaryGap, ContinuousMap.coe_mk]; ring
  rw [hsub, abs_mul, abs_of_nonneg (cubeBoundaryGap_nonneg k _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hF_bd y) (cubeBoundaryGap_nonneg k _)

/-- **Joint Laplace to Bounded-Continuous Weak Convergence Theorem.**
In any finite dimension `m : ℕ`, if nonnegative measurable random vectors `Xn n` and `Y`
satisfy joint Laplace convergence at every nonnegative integer multi-index `k : Fin m → ℕ`,
then `∫ F(Xn n) ∂μn n → ∫ F(Y) ∂μ` for every bounded continuous `F : (Fin m → ℝ) → ℝ`. -/
theorem bounded_continuous_tendsto_of_joint_laplace {m : ℕ}
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μn : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Xn : ∀ n, α n → Fin m → ℝ) (hXn_meas : ∀ n, Measurable (Xn n))
    (hXn_nn : ∀ n a i, 0 ≤ Xn n a i)
    {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    (Y : β → Fin m → ℝ) (hY_meas : Measurable Y) (hY_nn : ∀ b i, 0 ≤ Y b i)
    (hlap : ∀ k : Fin m → ℕ,
      Tendsto (fun n => ∫ a, Real.exp (-∑ i : Fin m, (k i : ℝ) * Xn n a i) ∂μn n) atTop
        (𝓝 (∫ b, Real.exp (-∑ i : Fin m, (k i : ℝ) * Y b i) ∂μ)))
    (F : (Fin m → ℝ) → ℝ) (hF_cont : Continuous F) (hF_bd : ∃ B : ℝ, ∀ y, |F y| ≤ B) :
    Tendsto (fun n => ∫ a, F (Xn n a) ∂μn n) atTop (𝓝 (∫ b, F (Y b) ∂μ)) := by
  obtain ⟨B₀, hB₀⟩ := hF_bd
  let B : ℝ := max B₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  have hF_bd' : ∀ y, |F y| ≤ B := fun y => (hB₀ y).trans ((le_max_left _ _).trans (by dsimp [B]; linarith))
  -- Translate joint Laplace hypothesis into monomial convergence on `Cube m`
  have hmono : ∀ k : Fin m → ℕ,
      Tendsto (fun n => ∫ a, cubeMonomial k (toCube (Xn n a)) ∂μn n) atTop
        (𝓝 (∫ b, cubeMonomial k (toCube (Y b)) ∂μ)) := fun k => by
    have h1 : ∀ n, (∫ a, cubeMonomial k (toCube (Xn n a)) ∂μn n) =
        ∫ a, Real.exp (-∑ i : Fin m, (k i : ℝ) * Xn n a i) ∂μn n := fun n =>
      integral_congr_ae (ae_of_all _ fun a => cubeMonomial_toCube_of_nonneg k (hXn_nn n a))
    have h2 : (∫ b, cubeMonomial k (toCube (Y b)) ∂μ) =
        ∫ b, Real.exp (-∑ i : Fin m, (k i : ℝ) * Y b i) ∂μ :=
      integral_congr_ae (ae_of_all _ fun b => cubeMonomial_toCube_of_nonneg k (hY_nn b))
    simp_rw [h1, h2]
    exact hlap k
  -- Boundary mass vanishes in the limit as `k → ∞` by dominated convergence
  have hgap_lim : Tendsto (fun k : ℕ => ∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun k : ℕ => ∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ) atTop
        (𝓝 (∫ _b : β, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
      · intro k
        exact ((cubeBoundaryGap k).continuous.measurable.comp
          ((toCube_continuous m).measurable.comp hY_meas)).aestronglyMeasurable
      · intro k
        exact ae_of_all _ fun b => by
          rw [Real.norm_eq_abs, abs_of_nonneg (cubeBoundaryGap_nonneg k _)]
          exact cubeBoundaryGap_le_one k _
      · refine ae_of_all _ fun b => ?_
        have hprod_pos : 0 < ∏ i : Fin m, (toCube (Y b) i : ℝ) :=
          Finset.prod_pos fun i _ => by rw [toCube_apply_of_nonneg (hY_nn b) i]; exact Real.exp_pos _
        have hprod_le : ∏ i : Fin m, (toCube (Y b) i : ℝ) ≤ 1 :=
          Finset.prod_le_one (fun i _ => (toCube (Y b) i).2.1) (fun i _ => (toCube (Y b) i).2.2)
        have hr0 : 0 ≤ 1 - ∏ i : Fin m, (toCube (Y b) i : ℝ) := by linarith
        have hr1 : 1 - ∏ i : Fin m, (toCube (Y b) i : ℝ) < 1 := by linarith
        exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa only [integral_zero] using hlim0
  -- Integrability of `F ∘ Xn` and `F ∘ Y`
  have hFXn_int : ∀ n, Integrable (fun a => F (Xn n a)) (μn n) := fun n =>
    Integrable.of_bound (hF_cont.measurable.comp (hXn_meas n)).aestronglyMeasurable B
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hF_bd' (Xn n a))
  have hFY_int : Integrable (fun b => F (Y b)) μ :=
    Integrable.of_bound (hF_cont.measurable.comp hY_meas).aestronglyMeasurable B
      (ae_of_all _ fun b => by simpa [Real.norm_eq_abs] using hF_bd' (Y b))
  -- Combine cutoff error and Stone–Weierstrass convergence
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hgap_lim.eventually (gt_mem_nhds (div_pos hε (by linarith : 0 < 4 * B))))
  have hk_gap : (∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ) < ε / (4 * B) := hk k le_rfl
  let G : C(Cube m, ℝ) := cutTest F hF_cont hF_bd' k
  have hG_lim := cube_continuous_tendsto_of_monomials μn Xn hXn_meas μ Y hY_meas hmono G
  have hgap_n_lim := cube_continuous_tendsto_of_monomials μn Xn hXn_meas μ Y hY_meas hmono (cubeBoundaryGap k)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hG_lim (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hgap_n_lim.eventually (gt_mem_nhds hk_gap))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : |(∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ b, G (toCube (Y b)) ∂μ)| < ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hn2 : (∫ a, cubeBoundaryGap k (toCube (Xn n a)) ∂μn n) < ε / (4 * B) :=
    hN₂ n ((le_max_right N₁ N₂).trans hn)
  have herr_n : |(∫ a, F (Xn n a) ∂μn n) - (∫ a, G (toCube (Xn n a)) ∂μn n)| ≤
      B * ∫ a, cubeBoundaryGap k (toCube (Xn n a)) ∂μn n := by
    rw [← integral_sub (hFXn_int n) (integrable_comp_cube (μn n) (hXn_meas n) G),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_comp_cube (μn n) (hXn_meas n) (cubeBoundaryGap k)).const_mul B)
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using abs_sub_cutTest_le F hF_cont hF_bd' k (hXn_nn n a))
  have herr_l : |(∫ b, G (toCube (Y b)) ∂μ) - (∫ b, F (Y b) ∂μ)| ≤
      B * ∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ := by
    rw [abs_sub_comm, ← integral_sub hFY_int (integrable_comp_cube μ hY_meas G),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_comp_cube μ hY_meas (cubeBoundaryGap k)).const_mul B)
      (ae_of_all _ fun b => by simpa [Real.norm_eq_abs] using abs_sub_cutTest_le F hF_cont hF_bd' k (hY_nn b))
  have hBn : B * ∫ a, cubeBoundaryGap k (toCube (Xn n a)) ∂μn n < ε / 4 := by
    calc B * ∫ a, cubeBoundaryGap k (toCube (Xn n a)) ∂μn n
        < B * (ε / (4 * B)) := mul_lt_mul_of_pos_left hn2 hB_pos
      _ = ε / 4 := by field_simp [hB_pos.ne']
  have hBl : B * ∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ < ε / 4 := by
    calc B * ∫ b, cubeBoundaryGap k (toCube (Y b)) ∂μ
        < B * (ε / (4 * B)) := mul_lt_mul_of_pos_left hk_gap hB_pos
      _ = ε / 4 := by field_simp [hB_pos.ne']
  rw [Real.dist_eq]
  calc |(∫ a, F (Xn n a) ∂μn n) - (∫ b, F (Y b) ∂μ)|
      = |((∫ a, F (Xn n a) ∂μn n) - (∫ a, G (toCube (Xn n a)) ∂μn n)) +
          (((∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ b, G (toCube (Y b)) ∂μ)) +
            ((∫ b, G (toCube (Y b)) ∂μ) - (∫ b, F (Y b) ∂μ)))| := by ring_nf
    _ ≤ |(∫ a, F (Xn n a) ∂μn n) - (∫ a, G (toCube (Xn n a)) ∂μn n)| +
          (|(∫ a, G (toCube (Xn n a)) ∂μn n) - (∫ b, G (toCube (Y b)) ∂μ)| +
            |(∫ b, G (toCube (Y b)) ∂μ) - (∫ b, F (Y b) ∂μ)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
    _ < ε := by linarith

end SixBirdsBH.Replica.Gravitational.PacketNative
