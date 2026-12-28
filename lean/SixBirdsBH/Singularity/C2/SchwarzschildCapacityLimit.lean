import SixBirdsBH.Singularity.C2.SchwarzschildCapacity
import SixBirdsQGGR.Continuum.AffineLineNull
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-! Schwarzschild Kruskal `L¹` kernel convergence and finite-to-continuum
whole-path capacity convergence (`prop:stationary` (iv)).

Working directly on the global Kruskal carrier `FullTarget` with its actual
spacetime measure `nativeMeasure M hM`, finite sampling `C2GlobalNativeSampling`,
and whole-path protocol `SchwarzschildCapacity`, this module proves:
1. Global timelike thickening in stereographic Kruskal coordinates along the
   joint direction `(-v, +v)` with `v = ((1, 1), 0)` yields at most one point
   of `frontier (nativeCausalSet M hM)` on every parallel affine line, hence
   exact zero product measure via `C2AffineLineNull`.
2. Atomlessness of `nativeMeasure M hM` yields exact zero product measure for
   the diagonal `{x = y}`, discharging the same-cell diagonal correction.
3. For every compactly contained, order-convex, null-frontier measurable window
   `U`, the finite step kernels `SchwarzschildCapacity.step M hM n U` converge
   in `L¹((nativeMeasure M hM).prod (nativeMeasure M hM))` to the continuum
   causal kernel `continuumCausalKernel M hM U`.
4. For every disjoint measurable null-frontier source/sink query `(S, T)`, the
   induced cell boundary selectors agree a.e. eventually, so
   `SchwarzschildCapacity.finiteMinimum M hM n U S T hST` converges to
   `continuumMinimum (nativeMeasure M hM) (continuumCausalKernel M hM U)
     (continuumBoundary S T hSm hTm hST)` in the same spacetime-volume-squared
   units. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Classical BigOperators Topology ENNReal

namespace SixBirdsBH.Singularity.C2.SchwarzschildCapacityLimit
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion
open C2NativePatches C2AffineLineNull C2NativeContinuumMinimum
open C2GlobalNativeSampling (mesh mesh_tendsto_zero)
open SixBirdsBH.Singularity.C2.SchwarzschildCapacity

section StereoArc

/-- Global strictly future-directed timelike direction in `StereoCoordinates = E2 × E2`:
constant `(dU, dV) = (1, 1)` and zero angular velocity. -/
def timelikeDir : StereoCoordinates :=
  (WithLp.toLp 2 ![1, 1], 0)

@[simp] theorem timelikeDir_fst_0 : timelikeDir.1 0 = 1 := rfl
@[simp] theorem timelikeDir_fst_1 : timelikeDir.1 1 = 1 := rfl
@[simp] theorem timelikeDir_snd : timelikeDir.2 = 0 := rfl

/-- Exact algebraic convexity of `U * V < 1` along any straight segment with
nonnegative radial coordinate increments `ΔU ≥ 0`, `ΔV ≥ 0`. -/
theorem uv_segment_lt_one {z₀ z₁ : StereoCoordinates}
    (hz₀ : z₀ ∈ coordinateDomain) (hz₁ : z₁ ∈ coordinateDomain)
    (hU : z₀.1 0 ≤ z₁.1 0) (hV : z₀.1 1 ≤ z₁.1 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z₀ + t • (z₁ - z₀) ∈ coordinateDomain := by
  change (z₀.1 0 + t * (z₁.1 0 - z₀.1 0)) * (z₀.1 1 + t * (z₁.1 1 - z₀.1 1)) < 1
  have hid :
      (z₀.1 0 + t * (z₁.1 0 - z₀.1 0)) * (z₀.1 1 + t * (z₁.1 1 - z₀.1 1)) =
      (1 - t) * (z₀.1 0 * z₀.1 1) + t * (z₁.1 0 * z₁.1 1) -
        t * (1 - t) * (z₁.1 0 - z₀.1 0) * (z₁.1 1 - z₀.1 1) := by ring
  rw [hid]
  have h0 : z₀.1 0 * z₀.1 1 < 1 := hz₀
  have h1 : z₁.1 0 * z₁.1 1 < 1 := hz₁
  have hprod : 0 ≤ t * (1 - t) * (z₁.1 0 - z₀.1 0) * (z₁.1 1 - z₀.1 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sub_nonneg.mpr hU)) (sub_nonneg.mpr hV)
  have hconv : (1 - t) * (z₀.1 0 * z₀.1 1) + t * (z₁.1 0 * z₁.1 1) < 1 := by
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1' : (1 - t) * (z₀.1 0 * z₀.1 1) ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left h0.le h1t
      have h2' : t * (z₁.1 0 * z₁.1 1) < t * 1 := mul_lt_mul_of_pos_left h1 htpos
      linarith
  linarith

/-- Orientation pairing in stereographic Kruskal coordinates is simply
`-(u.1 0 / 2 + coordinateC * u.1 1)`, hence nonpositive whenever `u.1 0 ≥ 0` and `u.1 1 ≥ 0`. -/
theorem coordinatePairing_orientation_nonpos (M : ℝ) (hM : 0 < M)
    {z : StereoCoordinates} (hz : z ∈ coordinateDomain)
    {u : StereoCoordinates} (hU : 0 ≤ u.1 0) (hV : 0 ≤ u.1 1) :
    coordinatePairing M hM z u (coordinateOrientation M hM z) ≤ 0 := by
  have hC : 0 < coordinateC M hM z := coordinateC_positive M hM hz
  unfold coordinatePairing coordinateOrientation
  have h0 : ![1, 1 / (2 * coordinateC M hM z)] 0 = 1 := rfl
  have h1 : ![1, 1 / (2 * coordinateC M hM z)] 1 = 1 / (2 * coordinateC M hM z) := rfl
  simp only [inner_zero_right, mul_zero, add_zero]
  rw [h0, h1]
  have hterm : 0 ≤ u.1 0 * (1 / (2 * coordinateC M hM z)) + u.1 1 * 1 := by
    positivity
  nlinarith

/-- Any straight line segment in `StereoCoordinates` with `ΔU ≥ 0`, `ΔV ≥ 0` and
nonpositive metric norm everywhere lifts via `spacetimeStereo p` to a genuine
`NativeFutureArc M hM`, hence establishes `NativeCausal`. -/
theorem stereoLine_nativeCausal (M : ℝ) (hM : 0 < M) (p : Sphere)
    {z₀ z₁ : StereoCoordinates}
    (hz₀ : z₀ ∈ coordinateDomain) (hz₁ : z₁ ∈ coordinateDomain)
    (hU : z₀.1 0 ≤ z₁.1 0) (hV : z₀.1 1 ≤ z₁.1 1)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      coordinatePairing M hM (z₀ + t • (z₁ - z₀)) (z₁ - z₀) (z₁ - z₀) ≤ 0) :
    NativeCausal M hM ⟨spacetimeStereo p z₀, hz₀⟩ ⟨spacetimeStereo p z₁, hz₁⟩ := by
  let dz : StereoCoordinates := z₁ - z₀
  let γ : ℝ → StereoCoordinates := fun t => z₀ + t • dz
  have hγ_in (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ coordinateDomain :=
    uv_segment_lt_one hz₀ hz₁ hU hV ht
  have hγ_deriv_U (t : ℝ) : HasDerivAt (fun s => (γ s).1 0) (dz.1 0) t := by
    have hfun : (fun s : ℝ => (γ s).1 0) = fun s => z₀.1 0 + s * dz.1 0 := by
      funext s; simp [γ]
    rw [hfun]
    simpa [one_mul] using ((hasDerivAt_id t).mul_const (dz.1 0)).const_add (z₀.1 0)
  have hγ_deriv_V (t : ℝ) : HasDerivAt (fun s => (γ s).1 1) (dz.1 1) t := by
    have hfun : (fun s : ℝ => (γ s).1 1) = fun s => z₀.1 1 + s * dz.1 1 := by
      funext s; simp [γ]
    rw [hfun]
    simpa [one_mul] using ((hasDerivAt_id t).mul_const (dz.1 1)).const_add (z₀.1 1)
  have hγ_deriv_w (t : ℝ) : HasDerivAt (fun s => (γ s).2) dz.2 t := by
    have hfun : (fun s : ℝ => (γ s).2) = fun s => z₀.2 + s • dz.2 := by
      funext s; simp [γ]
    rw [hfun]
    simpa [one_smul] using ((hasDerivAt_id t).smul_const dz.2).const_add z₀.2
  let arc : NativeFutureArc M hM :=
    { curve := fun t => spacetimeStereo p (γ t)
      velocity := fun t => (dz.1, inverseTangentMap p (γ t).2 dz.2)
      inside := fun t ht => hγ_in t ht
      derivativeU := fun t _ => hγ_deriv_U t
      derivativeV := fun t _ => hγ_deriv_V t
      derivativeAngular := fun t _ => by
        have hcomp : (fun s : ℝ => ((spacetimeStereo p (γ s)).2 : E3)) =
            fun s => ambientInverse p (γ s).2 := by
          funext s
          change (((chart p).symm (γ s).2 : Sphere) : E3) = ambientInverse p (γ s).2
          exact chart_inverse_ambient p (γ s).2
        rw [hcomp]
        exact (inverse_hasFDerivAt p (γ t).2).comp_hasDerivAt t (hγ_deriv_w t)
      future := fun t ht => by
        constructor
        · change productPairing M hM ((γ t).1, (chart p).symm (γ t).2)
            (dz.1, inverseTangentMap p (γ t).2 dz.2)
            (dz.1, inverseTangentMap p (γ t).2 dz.2) ≤ 0
          rw [product_coordinate_metric_return]
          exact hnorm t ht
        · change productPairing M hM ((γ t).1, (chart p).symm (γ t).2)
            (dz.1, inverseTangentMap p (γ t).2 dz.2)
            (productOrientation M hM ((γ t).1, (chart p).symm (γ t).2)) ≤ 0
          rw [orientation_chart_return, product_coordinate_metric_return]
          exact coordinatePairing_orientation_nonpos M hM (hγ_in t ht)
            (sub_nonneg.mpr hU) (sub_nonneg.mpr hV) }
  apply nativeCausal_of_arc arc
  · simp [arc, γ]
  · simp [arc, γ, dz]

/-- Joint continuity of `coordinatePairing M hM` on `coordinateDomain × StereoCoordinates`. -/
private theorem coordinatePairing_continuousOn (M : ℝ) (hM : 0 < M) :
    ContinuousOn (fun q : StereoCoordinates × StereoCoordinates =>
      coordinatePairing M hM q.1 q.2 q.2)
      (coordinateDomain ×ˢ (univ : Set StereoCoordinates)) := by
  have hC : ContinuousOn (fun q : StereoCoordinates × StereoCoordinates =>
      coordinateC M hM q.1) (coordinateDomain ×ˢ univ) :=
    (coordinateC_smooth M hM).continuousOn.comp continuous_fst.continuousOn
      (fun q hq => hq.1)
  have hr : ContinuousOn (fun q : StereoCoordinates × StereoCoordinates =>
      coordinateRadius M hM q.1) (coordinateDomain ×ˢ univ) :=
    (coordinateRadius_smooth M hM).continuousOn.comp continuous_fst.continuousOn
      (fun q hq => hq.1)
  have hlam : Continuous (fun q : StereoCoordinates × StereoCoordinates =>
      16 / (‖q.1.2‖ ^ 2 + 4) ^ 2) :=
    stereo_round_coefficient_smooth.continuous.comp (continuous_snd.comp continuous_fst)
  have hu0 : Continuous (fun q : StereoCoordinates × StereoCoordinates => q.2.1 0) :=
    (angleProj 0).continuous.comp (continuous_fst.comp continuous_snd)
  have hu1 : Continuous (fun q : StereoCoordinates × StereoCoordinates => q.2.1 1) :=
    (angleProj 1).continuous.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous (fun q : StereoCoordinates × StereoCoordinates => inner ℝ q.2.2 q.2.2) :=
    (continuous_snd.comp continuous_snd).inner (continuous_snd.comp continuous_snd)
  unfold coordinatePairing
  exact ((hC.neg).mul ((hu0.mul hu1).add (hu1.mul hu0)).continuousOn).add
    (((hr.pow 2).mul hlam.continuousOn).mul hw.continuousOn)

/-- Open-ball thickening along the global timelike direction `timelikeDir`:
for any `z ∈ coordinateDomain` and `t > 0` with `z + t • timelikeDir ∈ coordinateDomain`,
every point in a small ball around `z` causally precedes every point in a small ball
around `z + t • timelikeDir`. -/
theorem stereo_open_ball_causal (M : ℝ) (hM : 0 < M) (p : Sphere)
    {z : StereoCoordinates} (hz : z ∈ coordinateDomain)
    {t : ℝ} (ht : 0 < t) (hzt : z + t • timelikeDir ∈ coordinateDomain) :
    ∃ ε > 0, ∀ z' ∈ ball z ε, ∀ z'' ∈ ball (z + t • timelikeDir) ε,
      ∃ (hz' : z' ∈ coordinateDomain) (hz'' : z'' ∈ coordinateDomain),
        NativeCausal M hM ⟨spacetimeStereo p z', hz'⟩ ⟨spacetimeStereo p z'', hz''⟩ := by
  let z₁ : StereoCoordinates := z + t • timelikeDir
  have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, z + s • (z₁ - z) ∈ coordinateDomain := by
    intro s hs
    apply uv_segment_lt_one hz hzt
    · simp; linarith
    · simp; linarith
    · exact hs
  have hseg_neg : ∀ s ∈ Icc (0 : ℝ) 1,
      coordinatePairing M hM (z + s • (z₁ - z)) (z₁ - z) (z₁ - z) < 0 := by
    intro s hs
    have hdz : z₁ - z = t • timelikeDir := by simp [z₁]
    rw [hdz]
    have hC : 0 < coordinateC M hM (z + s • (t • timelikeDir)) :=
      coordinateC_positive M hM (by simpa [hdz] using hseg_in s hs)
    unfold coordinatePairing
    have h0 : (t • timelikeDir).1 0 = t := by simp [timelikeDir]
    have h1 : (t • timelikeDir).1 1 = t := by simp [timelikeDir]
    have h2 : (t • timelikeDir).2 = 0 := by simp [timelikeDir]
    rw [h0, h1, h2, inner_zero_right, mul_zero, add_zero]
    nlinarith [sq_pos_of_pos ht]
  -- Define continuous map F(z', z'', s) = (z' + s • (z'' - z'), z'' - z')
  let F : (StereoCoordinates × StereoCoordinates) × ℝ →
      StereoCoordinates × StereoCoordinates :=
    fun q => (q.1.1 + q.2 • (q.1.2 - q.1.1), q.1.2 - q.1.1)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun q : (StereoCoordinates × StereoCoordinates) × ℝ => q.1.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun q : (StereoCoordinates × StereoCoordinates) × ℝ => q.1.2) :=
      continuous_snd.comp continuous_fst
    have hs : Continuous (fun q : (StereoCoordinates × StereoCoordinates) × ℝ => q.2) :=
      continuous_snd
    exact (h1.add (hs.smul (h2.sub h1))).prodMk (h2.sub h1)
  let Good : Set (StereoCoordinates × StereoCoordinates) :=
    {w | w.1 ∈ coordinateDomain ∧ coordinatePairing M hM w.1 w.2 w.2 < 0}
  have hGood_open : IsOpen Good := by
    have hdom_open : IsOpen (coordinateDomain ×ˢ (univ : Set StereoCoordinates)) :=
      coordinateDomain_open.prod isOpen_univ
    have hpre := (coordinatePairing_continuousOn M hM).isOpen_inter_preimage hdom_open
      (isOpen_Iio (a := (0 : ℝ)))
    have heq : (coordinateDomain ×ˢ (univ : Set StereoCoordinates)) ∩
        (fun q : StereoCoordinates × StereoCoordinates =>
          coordinatePairing M hM q.1 q.2 q.2) ⁻¹' Iio 0 = Good := by
      ext w; simp [Good]
    rwa [heq] at hpre
  have hF_pre_open : IsOpen (F ⁻¹' Good) := hGood_open.preimage hF_cont
  have htube : ∀ s ∈ Icc (0 : ℝ) 1, ((z, z₁), s) ∈ F ⁻¹' Good := by
    intro s hs
    exact ⟨hseg_in s hs, hseg_neg s hs⟩
  -- Tube lemma on compact [0, 1] gives open neighborhood U of (z, z₁) with U × [0, 1] ⊆ F⁻¹(Good)
  obtain ⟨U, V, hU_open, _, hzU, hIccV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (z, z₁)))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hF_pre_open
      (by rintro ⟨p', s⟩ ⟨hp', hs⟩; rw [show p' = (z, z₁) from mem_singleton_iff.mp hp']; exact htube s hs)
  have hzU' : (z, z₁) ∈ U := hzU (mem_singleton _)
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU_open (z, z₁) hzU'
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.isOpen_iff.mp coordinateDomain_open z hz
  obtain ⟨ε₃, hε₃_pos, hball₃⟩ := Metric.isOpen_iff.mp coordinateDomain_open z₁ hzt
  let ε : ℝ := min (min ε₁ (min ε₂ ε₃)) (t / 4)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  refine ⟨ε, hε_pos, fun z' hz' z'' hz'' => ?_⟩
  have hz'_dom : z' ∈ coordinateDomain :=
    hball₂ (Metric.ball_subset_ball (by
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hz')
  have hz''_dom : z'' ∈ coordinateDomain :=
    hball₃ (Metric.ball_subset_ball (by
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hz'')
  have hpair_ball : (z', z'') ∈ ball (z, z₁) ε₁ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist z' z < ε₁ :=
      (Metric.mem_ball.mp hz').trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : dist z'' z₁ < ε₁ :=
      (Metric.mem_ball.mp hz'').trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact max_lt h1 h2
  have hpair_U : (z', z'') ∈ U := hball₁ hpair_ball
  have hcoord_le (i : Fin 2) : |z'.1 i - z.1 i| < t / 4 ∧ |z''.1 i - z₁.1 i| < t / 4 := by
    have h1 : dist z' z < t / 4 := (Metric.mem_ball.mp hz').trans_le (min_le_right _ _)
    have h2 : dist z'' z₁ < t / 4 := (Metric.mem_ball.mp hz'').trans_le (min_le_right _ _)
    have h1f : dist z'.1 z.1 ≤ dist z' z := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h2f : dist z''.1 z₁.1 ≤ dist z'' z₁ := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h1i : |z'.1 i - z.1 i| ≤ dist z'.1 z.1 := by
      simpa [Real.dist_eq] using (PiLp.norm_apply_le (z'.1 - z.1) i)
    have h2i : |z''.1 i - z₁.1 i| ≤ dist z''.1 z₁.1 := by
      simpa [Real.dist_eq] using (PiLp.norm_apply_le (z''.1 - z₁.1) i)
    exact ⟨lt_of_le_of_lt (h1i.trans h1f) h1, lt_of_le_of_lt (h2i.trans h2f) h2⟩
  have hU_le : z'.1 0 ≤ z''.1 0 := by
    have h1 := (abs_lt.mp (hcoord_le 0).1).2
    have h2 := (abs_lt.mp (hcoord_le 0).2).1
    have hz10 : z₁.1 0 = z.1 0 + t := by simp [z₁]
    linarith
  have hV_le : z'.1 1 ≤ z''.1 1 := by
    have h1 := (abs_lt.mp (hcoord_le 1).1).2
    have h2 := (abs_lt.mp (hcoord_le 1).2).1
    have hz11 : z₁.1 1 = z.1 1 + t := by simp [z₁]
    linarith
  refine ⟨hz'_dom, hz''_dom, stereoLine_nativeCausal M hM p hz'_dom hz''_dom hU_le hV_le ?_⟩
  intro s hs
  have hgood := hUV (mk_mem_prod hpair_U (hIccV hs))
  exact hgood.2.le

end StereoArc

section CausalFrontierNull

/-- The global Kruskal causal relation as a subset of `FullTarget × FullTarget`. -/
def nativeCausalSet (M : ℝ) (hM : 0 < M) : Set (FullTarget × FullTarget) :=
  {z | NativeCausal M hM z.1 z.2}

/-- Stereographic pullback of `nativeCausalSet M hM` to `StereoCoordinates × StereoCoordinates`. -/
def stereoCausalSet (M : ℝ) (hM : 0 < M) (p : Sphere) :
    Set (StereoCoordinates × StereoCoordinates) :=
  {q | ∃ (h1 : q.1 ∈ coordinateDomain) (h2 : q.2 ∈ coordinateDomain),
    NativeCausal M hM ⟨spacetimeStereo p q.1, h1⟩ ⟨spacetimeStereo p q.2, h2⟩}

/-- Joint timelike thickening direction `(-timelikeDir, +timelikeDir)` in 8D coordinates. -/
def jointTimelikeDir : StereoCoordinates × StereoCoordinates :=
  (-timelikeDir, timelikeDir)

/-- Advancing along `jointTimelikeDir = (-v, +v)` strictly moves any closure point
of `stereoCausalSet` into its interior. -/
theorem stereoCausalSet_advance_mem_interior (M : ℝ) (hM : 0 < M) (p : Sphere)
    {q : StereoCoordinates × StereoCoordinates} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (h1 : q + t₁ • jointTimelikeDir ∈ closure (stereoCausalSet M hM p))
    (h1_dom : q + t₁ • jointTimelikeDir ∈ coordinateDomain ×ˢ coordinateDomain)
    (h2_dom : q + t₂ • jointTimelikeDir ∈ coordinateDomain ×ˢ coordinateDomain) :
    q + t₂ • jointTimelikeDir ∈ interior (stereoCausalSet M hM p) := by
  let x₁ := (q + t₁ • jointTimelikeDir).1
  let y₁ := (q + t₁ • jointTimelikeDir).2
  let x₂ := (q + t₂ • jointTimelikeDir).1
  let y₂ := (q + t₂ • jointTimelikeDir).2
  let δ := t₂ - t₁
  have hδ : 0 < δ := sub_pos.mpr ht
  have hx_shift : x₂ + δ • timelikeDir = x₁ := by
    change (q.1 + t₂ • (-timelikeDir)) + (t₂ - t₁) • timelikeDir = q.1 + t₁ • (-timelikeDir)
    module
  have hy_shift : y₁ + δ • timelikeDir = y₂ := by
    change (q.2 + t₁ • timelikeDir) + (t₂ - t₁) • timelikeDir = q.2 + t₂ • timelikeDir
    module
  obtain ⟨ε₁, hε₁, hball_x⟩ := stereo_open_ball_causal M hM p h2_dom.1 hδ (by rw [hx_shift]; exact h1_dom.1)
  obtain ⟨ε₂, hε₂, hball_y⟩ := stereo_open_ball_causal M hM p h1_dom.2 hδ (by rw [hy_shift]; exact h2_dom.2)
  have hx_ball_open : IsOpen (ball x₁ ε₁ ×ˢ ball y₁ ε₂) := isOpen_ball.prod isOpen_ball
  have h1_mem : (x₁, y₁) ∈ ball x₁ ε₁ ×ˢ ball y₁ ε₂ :=
    ⟨Metric.mem_ball_self hε₁, Metric.mem_ball_self hε₂⟩
  obtain ⟨⟨x', y'⟩, hxy'_ball, hxy'_mem⟩ :=
    (_root_.mem_closure_iff.mp h1) _ hx_ball_open h1_mem
  obtain ⟨hx'_dom, hy'_dom, hxy'_caus⟩ := hxy'_mem
  apply mem_interior.mpr
  refine ⟨ball x₂ ε₁ ×ˢ ball y₂ ε₂, ?_, isOpen_ball.prod isOpen_ball,
    ⟨Metric.mem_ball_self hε₁, Metric.mem_ball_self hε₂⟩⟩
  rintro ⟨x'', y''⟩ ⟨hx'', hy''⟩
  have hx'_in : x' ∈ ball (x₂ + δ • timelikeDir) ε₁ := by rw [hx_shift]; exact hxy'_ball.1
  have hy''_in : y'' ∈ ball (y₁ + δ • timelikeDir) ε₂ := by rw [hy_shift]; exact hy''
  obtain ⟨hx''_dom, hx'_dom', hx''_x'⟩ := hball_x x'' hx'' x' hx'_in
  obtain ⟨hy'_dom', hy''_dom, hy'_y''⟩ := hball_y y' hxy'_ball.2 y'' hy''_in
  exact ⟨hx''_dom, hy''_dom,
    nativeCausal_trans (nativeCausal_trans hx''_x' hxy'_caus) hy'_y''⟩

/-- Every parallel line in direction `jointTimelikeDir` meets
`frontier (stereoCausalSet M hM p) ∩ (coordinateDomain ×ˢ coordinateDomain)`
in at most one point. -/
theorem stereoCausalFrontier_line_subsingleton (M : ℝ) (hM : 0 < M) (p : Sphere)
    (q : StereoCoordinates × StereoCoordinates) :
    ({t : ℝ | q + t • jointTimelikeDir ∈
      frontier (stereoCausalSet M hM p) ∩ (coordinateDomain ×ˢ coordinateDomain)}).Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hint := stereoCausalSet_advance_mem_interior M hM p hlt ht₁.1.1 ht₁.2 ht₂.2
    exact ht₂.1.2 hint
  · have hint := stereoCausalSet_advance_mem_interior M hM p hgt ht₂.1.1 ht₂.2 ht₁.2
    exact ht₁.1.2 hint

/-- The stereographic causal frontier inside `coordinateDomain × coordinateDomain`
has exact zero 8D Lebesgue measure. -/
theorem stereoCausalFrontier_volume_zero (M : ℝ) (hM : 0 < M) (p : Sphere) :
    ((volume : Measure StereoCoordinates).prod (volume : Measure StereoCoordinates))
      (frontier (stereoCausalSet M hM p) ∩ (coordinateDomain ×ˢ coordinateDomain)) = 0 := by
  have hmeas : MeasurableSet
      (frontier (stereoCausalSet M hM p) ∩ (coordinateDomain ×ˢ coordinateDomain)) :=
    isClosed_frontier.measurableSet.inter (coordinateDomain_open.prod coordinateDomain_open).measurableSet
  let vol4 : Measure StereoCoordinates := (volume : Measure E2).prod (volume : Measure E2)
  have hvol : (volume : Measure StereoCoordinates) = vol4 := Measure.volume_eq_prod _ _
  rw [hvol]
  exact product_measure_zero_of_line_subsingleton vol4 vol4
    hmeas jointTimelikeDir (stereoCausalFrontier_line_subsingleton M hM p)

/-- The stereographic chart misses only the single pole `{p}`, which has zero
`nativeMeasure M hM` measure. -/
theorem pole_nativeMeasure_zero (M : ℝ) (hM : 0 < M) (p : Sphere) :
    nativeMeasure M hM {x : FullTarget | x.val.2 = p} = 0 := by
  rw [C2GlobalNativeSampling.nativeMeasure_apply]
  have hsub : Subtype.val '' {x : FullTarget | x.val.2 = p} ⊆ (univ : Set E2) ×ˢ ({p} : Set Sphere) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_univ _, hx⟩
  apply measure_mono_null hsub
  rw [spacetimeMeasure, withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton p))]
  apply setLIntegral_measure_zero _ _
  rw [Measure.prod_prod, surface_pole_null, mul_zero]

/-- `stereoCoordinateMeasure M hM` is absolutely continuous with respect to
4D Lebesgue volume on `StereoCoordinates`. -/
theorem stereoCoordinateMeasure_ac_volume (M : ℝ) (hM : 0 < M) :
    stereoCoordinateMeasure M hM ≪ (volume : Measure StereoCoordinates) := by
  rw [coordinate_metric_volume_return]
  exact withDensity_absolutelyContinuous _ _

/-- Embedding of `coordinateDomain` into `FullTarget` via `spacetimeStereo p`. -/
private def targetStereo (p : Sphere) :
    {z : StereoCoordinates // z ∈ coordinateDomain} → FullTarget :=
  fun z => ⟨spacetimeStereo p z.val, z.property⟩

private theorem targetStereo_isOpenEmbedding (p : Sphere) :
    Topology.IsOpenEmbedding (targetStereo p) := by
  have hcont : Continuous (targetStereo p) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((stereo_continuous p).comp (continuous_snd.comp continuous_subtype_val))
    |>.subtype_mk _
  have hinj : Function.Injective (targetStereo p) := by
    intro a b hab
    have hval : (a.val.1, stereo p a.val.2) = (b.val.1, stereo p b.val.2) := congrArg Subtype.val hab
    apply Subtype.ext
    apply Prod.ext
    · exact (Prod.mk.inj hval).1
    · exact stereo_injective p (Prod.mk.inj hval).2
  let inv : {x : FullTarget // x.val.2 ≠ p} → {z : StereoCoordinates // z ∈ coordinateDomain} :=
    fun x => ⟨(x.val.val.1, chart p x.val.val.2), x.val.property⟩
  have hopen_ne : IsOpen {x : FullTarget | x.val.2 ≠ p} :=
    isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val)
  have hcont_inv : Continuous inv := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    · have hc : ContinuousOn (chart p) {q : Sphere | q ≠ p} := by
        simpa [chart_source] using (chart p).continuousOn
      exact hc.comp_continuous (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun x => x.property)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_
  intro U hU
  have hsub_open : IsOpen (inv ⁻¹' U) := hU.preimage hcont_inv
  have himg : targetStereo p '' U = Subtype.val '' (inv ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨targetStereo p z, stereo_ne_pole p z.val.2⟩, ?_, rfl⟩
      change ⟨(z.val.1, chart p (stereo p z.val.2)), z.property⟩ ∈ U
      have heq' : (⟨(z.val.1, chart p (stereo p z.val.2)), z.property⟩ :
          {z : StereoCoordinates // z ∈ coordinateDomain}) = z := by
        apply Subtype.ext; apply Prod.ext; · rfl
        · exact stereo_right_inverse p z.val.2
      rwa [heq']
    · rintro ⟨⟨x', hx'⟩, hxU, rfl⟩
      refine ⟨inv ⟨x', hx'⟩, hxU, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (chart p).left_inv (by simpa [chart_source] using hx')
  rw [himg]
  exact hopen_ne.isOpenMap_subtype_val _ hsub_open

/-- `spacetimeMeasure M hM` is σ-finite, witnessed by `productDomainᶜ` together with
the compact exhaustion stages `stage n`. -/
private instance spacetimeMeasure_sigmaFinite (M : ℝ) (hM : 0 < M) :
    SigmaFinite (spacetimeMeasure M hM) := by
  let s : ℕ → Set ProductSpace := fun n =>
    match n with
    | 0 => productDomainᶜ
    | k + 1 => stage k
  refine ⟨⟨{
    set := s
    set_mem := fun _ => mem_univ _
    finite := fun n => by
      cases n with
      | zero =>
        change spacetimeMeasure M hM productDomainᶜ < ∞
        rw [spacetimeMeasure_outside]
        exact ENNReal.zero_lt_top
      | succ k =>
        exact stage_mass_lt_top M hM k
    spanning := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ productDomain
      · obtain ⟨k, hk⟩ := targetStage_cofinal (isCompact_singleton (x := (⟨x, hx⟩ : FullTarget)))
        exact mem_iUnion.mpr ⟨k + 1, hk (mem_singleton _)⟩
      · exact mem_iUnion.mpr ⟨0, hx⟩
  }⟩⟩

/-- `stereoCoordinateMeasure M hM` is σ-finite, pulled back from `spacetimeMeasure M hM`
along `spacetimeStereo north`. -/
private instance stereoCoordinateMeasure_sigmaFinite (M : ℝ) (hM : 0 < M) :
    SigmaFinite (stereoCoordinateMeasure M hM) := by
  let s : ℕ → Set ProductSpace := fun n =>
    match n with
    | 0 => productDomainᶜ
    | k + 1 => stage k
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n => by
    cases n with
    | zero => exact productDomain_open.measurableSet.compl
    | succ k => exact (stage_compact k).measurableSet
  have hMP := spacetimeStereo_measurePreserving M hM north
  refine ⟨⟨{
    set := fun n => spacetimeStereo north ⁻¹' s n
    set_mem := fun _ => mem_univ _
    finite := fun n => by
      rw [hMP.measure_preimage (hs_meas n).nullMeasurableSet]
      cases n with
      | zero =>
        change spacetimeMeasure M hM productDomainᶜ < ∞
        rw [spacetimeMeasure_outside]
        exact ENNReal.zero_lt_top
      | succ k =>
        exact stage_mass_lt_top M hM k
    spanning := by
      apply eq_univ_of_forall
      intro z
      by_cases hz : spacetimeStereo north z ∈ productDomain
      · obtain ⟨k, hk⟩ := targetStage_cofinal
          (isCompact_singleton (x := (⟨spacetimeStereo north z, hz⟩ : FullTarget)))
        exact mem_iUnion.mpr ⟨k + 1, hk (mem_singleton _)⟩
      · exact mem_iUnion.mpr ⟨0, hz⟩
  }⟩⟩

/-- Global Schwarzschild causal frontier nullity: `frontier (nativeCausalSet M hM)`
has exact zero product measure under `(nativeMeasure M hM).prod (nativeMeasure M hM)`. -/
theorem nativeCausal_frontier_measure_zero (M : ℝ) (hM : 0 < M) :
    ((nativeMeasure M hM).prod (nativeMeasure M hM)) (frontier (nativeCausalSet M hM)) = 0 := by
  let μ := nativeMeasure M hM
  let p : Sphere := north
  let PoleSet : Set FullTarget := {x : FullTarget | x.val.2 = p}
  let Good : Set (FullTarget × FullTarget) := PoleSetᶜ ×ˢ PoleSetᶜ
  have hpole : μ PoleSet = 0 := pole_nativeMeasure_zero M hM p
  have hcomp_null : (μ.prod μ) Goodᶜ = 0 := by
    have hsub : Goodᶜ ⊆ (PoleSet ×ˢ univ) ∪ (univ ×ˢ PoleSet) := by
      rintro ⟨x, y⟩ hxy
      by_cases hx : x ∈ PoleSet
      · exact Or.inl ⟨hx, mem_univ _⟩
      · by_cases hy : y ∈ PoleSet
        · exact Or.inr ⟨mem_univ _, hy⟩
        · exact False.elim (hxy ⟨hx, hy⟩)
    apply measure_mono_null hsub
    refine measure_union_null ?_ ?_
    · simpa only [Set.prod_univ] using
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).preimage_null hpole
    · simpa only [Set.univ_prod] using
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).preimage_null hpole
  -- Split frontier into Good and Goodᶜ
  have hsplit : frontier (nativeCausalSet M hM) ⊆
      (frontier (nativeCausalSet M hM) ∩ Good) ∪ Goodᶜ := by
    intro z hz
    by_cases hzg : z ∈ Good
    · exact Or.inl ⟨hz, hzg⟩
    · exact Or.inr hzg
  apply measure_mono_null hsplit
  refine measure_union_null ?_ hcomp_null
  -- Pull back along targetStereo p × targetStereo p and transport measure
  let emb := Prod.map (targetStereo p) (targetStereo p)
  have hemb_open : Topology.IsOpenEmbedding emb :=
    (targetStereo_isOpenEmbedding p).prodMap (targetStereo_isOpenEmbedding p)
  let embDom : {z : StereoCoordinates // z ∈ coordinateDomain} ×
      {z : StereoCoordinates // z ∈ coordinateDomain} →
      StereoCoordinates × StereoCoordinates :=
    Prod.map Subtype.val Subtype.val
  have hembDom_open : Topology.IsOpenEmbedding embDom :=
    (coordinateDomain_open.isOpenEmbedding_subtypeVal).prodMap
      coordinateDomain_open.isOpenEmbedding_subtypeVal
  have hpre_eq : emb ⁻¹' nativeCausalSet M hM = embDom ⁻¹' stereoCausalSet M hM p := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp [emb, embDom, targetStereo, nativeCausalSet, stereoCausalSet]
  have hpre_front : emb ⁻¹' frontier (nativeCausalSet M hM) =
      embDom ⁻¹' frontier (stereoCausalSet M hM p) := by
    rw [hemb_open.isOpenMap.preimage_frontier_eq_frontier_preimage hemb_open.continuous,
      hpre_eq,
      ← hembDom_open.isOpenMap.preimage_frontier_eq_frontier_preimage hembDom_open.continuous]
  -- Measure transport via spacetimeStereo_measurePreserving
  let F : StereoCoordinates × StereoCoordinates → ProductSpace × ProductSpace :=
    Prod.map (spacetimeStereo p) (spacetimeStereo p)
  have hMP : MeasurePreserving F
      ((stereoCoordinateMeasure M hM).prod (stereoCoordinateMeasure M hM))
      ((spacetimeMeasure M hM).prod (spacetimeMeasure M hM)) :=
    (spacetimeStereo_measurePreserving M hM p).prod (spacetimeStereo_measurePreserving M hM p)
  have hinc : Measure.map (Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val)
      (μ.prod μ) = ((spacetimeMeasure M hM).restrict productDomain).prod
        ((spacetimeMeasure M hM).restrict productDomain) := by
    rw [← Measure.map_prod_map _ _ continuous_subtype_val.measurable continuous_subtype_val.measurable,
      C2GlobalNativeSampling.nativeMeasure_ambient_return]
  let S_amb : Set (ProductSpace × ProductSpace) :=
    Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val ''
      (frontier (nativeCausalSet M hM) ∩ Good)
  have hS_meas : MeasurableSet S_amb := by
    have hme : MeasurableEmbedding (Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val) :=
      (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet).prodMap
        (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet)
    have hfg : MeasurableSet (frontier (nativeCausalSet M hM) ∩ Good) :=
      isClosed_frontier.measurableSet.inter
        ((isClosed_singleton.isOpen_compl.preimage
          (continuous_snd.comp continuous_subtype_val)).measurableSet.prod
        (isClosed_singleton.isOpen_compl.preimage
          (continuous_snd.comp continuous_subtype_val)).measurableSet)
    exact hme.measurableSet_image.mpr hfg
  have hpre_S : F ⁻¹' S_amb ⊆
      frontier (stereoCausalSet M hM p) ∩ (coordinateDomain ×ˢ coordinateDomain) := by
    rintro ⟨a, b⟩ hab
    rcases hab with ⟨⟨x, y⟩, ⟨hfront, hxG, hyG⟩, hEq⟩
    have ha_eq : spacetimeStereo p a = x.val := (congrArg Prod.fst hEq).symm
    have hb_eq : spacetimeStereo p b = y.val := (congrArg Prod.snd hEq).symm
    have ha_dom : a ∈ coordinateDomain := by
      change a.1 0 * a.1 1 < 1
      have h1 : a.1 = x.val.1 := congrArg Prod.fst ha_eq
      rw [h1]; exact x.property
    have hb_dom : b ∈ coordinateDomain := by
      change b.1 0 * b.1 1 < 1
      have h1 : b.1 = y.val.1 := congrArg Prod.fst hb_eq
      rw [h1]; exact y.property
    have hab_eq : emb (⟨a, ha_dom⟩, ⟨b, hb_dom⟩) = (x, y) := by
      apply Prod.ext <;> apply Subtype.ext
      · exact ha_eq
      · exact hb_eq
    have hmem : (⟨a, ha_dom⟩, ⟨b, hb_dom⟩) ∈ emb ⁻¹' frontier (nativeCausalSet M hM) := by
      change emb (⟨a, ha_dom⟩, ⟨b, hb_dom⟩) ∈ frontier (nativeCausalSet M hM)
      rw [hab_eq]; exact hfront
    rw [hpre_front] at hmem
    exact ⟨hmem, ha_dom, hb_dom⟩
  have hstereo_null : ((stereoCoordinateMeasure M hM).prod (stereoCoordinateMeasure M hM))
      (F ⁻¹' S_amb) = 0 := by
    apply measure_mono_null hpre_S
    have hac : (stereoCoordinateMeasure M hM).prod (stereoCoordinateMeasure M hM) ≪
        (volume : Measure StereoCoordinates).prod (volume : Measure StereoCoordinates) :=
      (stereoCoordinateMeasure_ac_volume M hM).prod (stereoCoordinateMeasure_ac_volume M hM)
    exact hac (stereoCausalFrontier_volume_zero M hM p)
  have hamb_null : ((spacetimeMeasure M hM).prod (spacetimeMeasure M hM)) S_amb = 0 := by
    rw [← hMP.map_eq, Measure.map_apply hMP.measurable hS_meas]
    exact hstereo_null
  have hme : MeasurableEmbedding (Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val) :=
    (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet).prodMap
      (MeasurableEmbedding.subtype_coe productDomain_open.measurableSet)
  have hμ_eq : (μ.prod μ) (frontier (nativeCausalSet M hM) ∩ Good) =
      ((spacetimeMeasure M hM).restrict productDomain).prod
        ((spacetimeMeasure M hM).restrict productDomain) S_amb := by
    rw [← hinc]
    symm
    calc Measure.map (Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val) (μ.prod μ) S_amb
        = (μ.prod μ) (Prod.map (Subtype.val : FullTarget → ProductSpace) Subtype.val ⁻¹' S_amb) :=
          Measure.map_apply hme.measurable hS_meas
      _ = (μ.prod μ) (frontier (nativeCausalSet M hM) ∩ Good) := by
          dsimp only [S_amb]
          congr 1
          exact Set.preimage_image_eq _ (Subtype.val_injective.prodMap Subtype.val_injective)
  rw [hμ_eq]
  have hle : ((spacetimeMeasure M hM).restrict productDomain).prod
      ((spacetimeMeasure M hM).restrict productDomain) S_amb ≤
      ((spacetimeMeasure M hM).prod (spacetimeMeasure M hM)) S_amb := by
    rw [Measure.prod_apply hS_meas, Measure.prod_apply hS_meas]
    calc ∫⁻ x, ((spacetimeMeasure M hM).restrict productDomain) (Prod.mk x ⁻¹' S_amb)
            ∂((spacetimeMeasure M hM).restrict productDomain)
        ≤ ∫⁻ x, (spacetimeMeasure M hM) (Prod.mk x ⁻¹' S_amb)
            ∂((spacetimeMeasure M hM).restrict productDomain) :=
          lintegral_mono fun x => Measure.restrict_le_self _
      _ ≤ ∫⁻ x, (spacetimeMeasure M hM) (Prod.mk x ⁻¹' S_amb) ∂(spacetimeMeasure M hM) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  exact le_antisymm (hle.trans hamb_null.le) (zero_le _)

/-- `nativeMeasure M hM` has no atoms, inherited from 4D Lebesgue measure via
`spacetimeStereo_measurePreserving` and nullity of `{north}`. -/
instance nativeMeasure_noAtoms (M : ℝ) (hM : 0 < M) : NoAtoms (nativeMeasure M hM) where
  measure_singleton x := by
    by_cases hx : x.val.2 = north
    · exact measure_mono_null (fun y hy => by rw [mem_singleton_iff.mp hy]; exact hx)
        (pole_nativeMeasure_zero M hM north)
    · rw [C2GlobalNativeSampling.nativeMeasure_apply]
      have hMP := spacetimeStereo_measurePreserving M hM north
      have hpre : spacetimeStereo north ⁻¹' (Subtype.val '' {x}) ⊆
          {(x.val.1, chart north x.val.2)} := by
        intro z hz
        rcases hz with ⟨y, hy, hy_eq⟩
        have hyx : y = x := mem_singleton_iff.mp hy
        rw [hyx] at hy_eq
        rw [mem_singleton_iff]
        apply Prod.ext
        · exact (congrArg Prod.fst hy_eq).symm
        · have h2 : stereo north z.2 = x.val.2 := (congrArg Prod.snd hy_eq).symm
          rw [← h2, stereo_right_inverse]
      rw [← hMP.map_eq, Measure.map_apply hMP.measurable (by
        rw [Set.image_singleton]; exact measurableSet_singleton _)]
      apply measure_mono_null hpre
      apply stereoCoordinateMeasure_ac_volume M hM
      rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
        measure_singleton, zero_mul]

/-- The diagonal `{(x, y) | x = y}` has exact zero product measure under
`(nativeMeasure M hM).prod (nativeMeasure M hM)`. -/
theorem native_diagonal_measure_zero (M : ℝ) (hM : 0 < M) :
    ((nativeMeasure M hM).prod (nativeMeasure M hM))
      {z : FullTarget × FullTarget | z.1 = z.2} = 0 := by
  have hmeas : MeasurableSet {z : FullTarget × FullTarget | z.1 = z.2} :=
    isClosed_diagonal.measurableSet
  rw [Measure.prod_apply hmeas]
  have hpt (x : FullTarget) :
      nativeMeasure M hM (Prod.mk x ⁻¹' {z : FullTarget × FullTarget | z.1 = z.2}) = 0 := by
    have heq : Prod.mk x ⁻¹' {z : FullTarget × FullTarget | z.1 = z.2} = {x} := by
      ext y; simp [eq_comm]
    rw [heq]
    exact measure_singleton x
  simp_rw [hpt]
  exact lintegral_zero

end CausalFrontierNull

section L1AndCapacityLimit

/-- Continuum causal kernel on a window `U`: `1` on `(NativeCausal M hM z.1 z.2) ∧ z.1 ∈ U ∧ z.2 ∈ U`,
and `0` elsewhere. -/
def continuumCausalKernel (M : ℝ) (hM : 0 < M) (U : Set FullTarget) :
    FullTarget × FullTarget → ℝ :=
  fun z => if NativeCausal M hM z.1 z.2 ∧ z.1 ∈ U ∧ z.2 ∈ U then 1 else 0

/-- Continuum boundary data directly from disjoint measurable source and sink sets `S, T`. -/
def continuumBoundary (S T : Set FullTarget)
    (hSm : MeasurableSet S) (hTm : MeasurableSet T) (hST : Disjoint S T) :
    BoundaryData (X := FullTarget) where
  sources := S
  sinks := T
  sources_measurable := hSm
  sinks_measurable := hTm
  separated := hST

/-- Every compactly contained window `U` has a fixed compact stage `targetStage (N + 1)`
that eventually contains every cell `cell M hM n i` whose site lies in `U`. -/
theorem eventually_window_cells_subset_stage (M : ℝ) (hM : 0 < M)
    {U : Set FullTarget} (hUc : IsCompact (closure U)) :
    ∃ N : ℕ, U ⊆ targetStage (N + 1) ∧
      ∀ᶠ n in atTop, ∀ i : Label M hM n, site M hM n i ∈ U →
        cell M hM n i ⊆ targetStage (N + 1) := by
  obtain ⟨N, hN⟩ := targetStage_cofinal hUc
  have hsub_int : closure U ⊆ interior (targetStage (N + 1)) := by
    have h1 : Subtype.val '' closure U ⊆ stage N := by
      rintro _ ⟨x, hx, rfl⟩; exact hN hx
    have h2 : Subtype.val '' closure U ⊆ interior (stage (N + 1)) :=
      h1.trans (stage_subset_interior_succ N)
    intro x hx
    have hx_int : x.val ∈ interior (stage (N + 1)) := h2 ⟨x, hx, rfl⟩
    have hopen : IsOpen ((Subtype.val : FullTarget → ProductSpace) ⁻¹' interior (stage (N + 1))) :=
      isOpen_interior.preimage continuous_subtype_val
    have hsub : (Subtype.val : FullTarget → ProductSpace) ⁻¹' interior (stage (N + 1)) ⊆
        targetStage (N + 1) := fun y hy => interior_subset (s := stage (N + 1)) hy
    exact (hopen.subset_interior_iff.mpr hsub) hx_int
  obtain ⟨δ, hδ, hthick⟩ := hUc.exists_cthickening_subset_open isOpen_interior hsub_int
  have hU_sub : U ⊆ targetStage (N + 1) :=
    subset_closure.trans (hsub_int.trans interior_subset)
  refine ⟨N, hU_sub, ?_⟩
  have hmesh_ev : ∀ᶠ n in atTop, mesh M hM n / 2 < δ := by
    have ht : Tendsto (fun n => mesh M hM n / 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_div] using (mesh_tendsto_zero M hM).div_const (2 : ℝ)
    exact ht.eventually (gt_mem_nhds hδ)
  filter_upwards [hmesh_ev] with n hn i hi x hx
  rcases hx with ⟨y, hy, rfl⟩
  have hdist : dist y.val (site M hM n i) < mesh M hM n / 2 := by
    have hraw : C2GlobalNativeSampling.raw M hM n y = i.val := hy
    simpa only [C2GlobalNativeSampling.site, hraw] using C2GlobalNativeSampling.raw_close M hM n y
  have hmem_thick : y.val ∈ cthickening δ (closure U) :=
    mem_cthickening_of_dist_le y.val (site M hM n i) δ (closure U)
      (subset_closure hi) (hdist.trans hn).le
  exact interior_subset (hthick hmem_thick)

/-- Integrability of `continuumCausalKernel M hM U` on `(nativeMeasure M hM).prod (nativeMeasure M hM)`
for every compactly contained measurable window `U`. -/
theorem continuumCausalKernel_integrable (M : ℝ) (hM : 0 < M)
    {U : Set FullTarget} (hUm : MeasurableSet U) (hUc : IsCompact (closure U)) :
    Integrable (continuumCausalKernel M hM U) ((nativeMeasure M hM).prod (nativeMeasure M hM)) := by
  let μ := nativeMeasure M hM
  obtain ⟨N, hUN⟩ := targetStage_cofinal hUc
  let K_int : FullTarget × FullTarget → ℝ :=
    (interior (nativeCausalSet M hM) ∩ (U ×ˢ U)).indicator (fun _ => (1 : ℝ))
  have hK_meas : MeasurableSet (interior (nativeCausalSet M hM) ∩ (U ×ˢ U)) :=
    isOpen_interior.measurableSet.inter (hUm.prod hUm)
  have hK_sub : interior (nativeCausalSet M hM) ∩ (U ×ˢ U) ⊆ targetStage N ×ˢ targetStage N := by
    rintro ⟨x, y⟩ ⟨_, hx, hy⟩
    exact ⟨hUN (subset_closure hx), hUN (subset_closure hy)⟩
  have hK_fin : (μ.prod μ) (interior (nativeCausalSet M hM) ∩ (U ×ˢ U)) ≠ ∞ := by
    apply ne_of_lt
    apply (measure_mono hK_sub).trans_lt
    rw [Measure.prod_prod, C2GlobalNativeSampling.nativeMeasure_stage]
    exact ENNReal.mul_lt_top (stage_mass_lt_top M hM N) (stage_mass_lt_top M hM N)
  have hK_int : Integrable K_int (μ.prod μ) :=
    (integrableOn_const hK_fin).integrable_indicator hK_meas
  have hae : K_int =ᵐ[μ.prod μ] continuumCausalKernel M hM U := by
    have hnull := nativeCausal_frontier_measure_zero M hM
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    have hnotfront : z ∉ frontier (nativeCausalSet M hM) := hz
    by_cases hc : NativeCausal M hM z.1 z.2
    · have hint : z ∈ interior (nativeCausalSet M hM) := by
        by_contra hni
        exact hnotfront ⟨subset_closure hc, hni⟩
      by_cases hU : z.1 ∈ U ∧ z.2 ∈ U
      · simp [K_int, continuumCausalKernel, hc, hint, hU]
      · simp [K_int, continuumCausalKernel, hc, hint, hU]
    · have hni : z ∉ interior (nativeCausalSet M hM) :=
        fun hi => hc (interior_subset (s := nativeCausalSet M hM) hi)
      simp [K_int, continuumCausalKernel, hc, hni]
  exact hK_int.congr hae

/-- Helper: if `x ∉ frontier A` and `y_n → x`, then `y_n ∈ A ↔ x ∈ A` eventually. -/
private theorem eventually_mem_iff_of_not_frontier {X : Type*} [TopologicalSpace X]
    {A : Set X} {x : X} (hx : x ∉ frontier A) {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n ∈ A ↔ x ∈ A := by
  by_cases hA : x ∈ A
  · have hint : x ∈ interior A := by
      by_contra hni
      exact hx ⟨subset_closure hA, hni⟩
    filter_upwards [hu.eventually (isOpen_interior.mem_nhds hint)] with n hn
    exact ⟨fun _ => hA, fun _ => interior_subset hn⟩
  · have hcl : x ∉ closure A := fun hc => hx ⟨hc, fun hi => hA (interior_subset hi)⟩
    have hopen : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hu.eventually (hopen.mem_nhds hcl)] with n hn
    exact ⟨fun huA => False.elim (hn (subset_closure huA)), fun hxA => False.elim (hA hxA)⟩

/-- Helper: evaluate `SchwarzschildCapacity.step M hM n U (x, y)` on cell `(i, j)`. -/
private theorem step_eval_of_mem_cells (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    {x y : FullTarget} {i j : Label M hM n}
    (hx : x ∈ cell M hM n i) (hy : y ∈ cell M hM n j) :
    step M hM n U (x, y) = density M hM n U i j := by
  unfold step stepKernel
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (Set.mk_mem_prod hx hy) _
    · intro j' _ hj'
      have hnot : y ∉ cell M hM n j' :=
        fun h => Set.disjoint_left.mp (cell_disjoint M hM n hj'.symm) hy h
      exact Set.indicator_of_notMem (fun h => hnot h.2) _
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hnot : x ∉ cell M hM n i' :=
      fun h => Set.disjoint_left.mp (cell_disjoint M hM n hi'.symm) hx h
    exact Set.indicator_of_notMem (fun h => hnot h.1) _
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Helper: `step M hM n U (x, y)` is bounded in `[0, 1]` everywhere. -/
private theorem step_nonneg_and_le_one (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (z : FullTarget × FullTarget) :
    0 ≤ step M hM n U z ∧ step M hM n U z ≤ 1 := by
  by_cases h1 : ∃ i : Label M hM n, z.1 ∈ cell M hM n i
  · by_cases h2 : ∃ j : Label M hM n, z.2 ∈ cell M hM n j
    · rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
      rw [step_eval_of_mem_cells M hM n U hi hj]
      unfold SchwarzschildCapacity.density; split_ifs <;> norm_num
    · have hz : step M hM n U z = 0 := by
        unfold step stepKernel
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        exact Set.indicator_of_notMem (fun h => h2 ⟨j, h.2⟩) _
      rw [hz]; norm_num
  · have hz : step M hM n U z = 0 := by
      unfold step stepKernel
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      exact Set.indicator_of_notMem (fun h => h1 ⟨i, h.1⟩) _
    rw [hz]; norm_num

/-- Main `L¹` kernel convergence theorem for Schwarzschild Kruskal:
for every compactly contained, order-convex, measurable, null-frontier window `U`,
the finite whole-path step kernels `SchwarzschildCapacity.step M hM n U` converge in
`L¹((nativeMeasure M hM).prod (nativeMeasure M hM))` to `continuumCausalKernel M hM U`. -/
theorem schwarzschild_L1_kernel_tendsto (M : ℝ) (hM : 0 < M)
    (U : Set FullTarget) (hUm : MeasurableSet U) (hUc : IsCompact (closure U))
    (hUconv : NativeOrderConvex M hM U) (hUf : nativeMeasure M hM (frontier U) = 0) :
    Tendsto (fun n => ∫ z, |step M hM n U z - continuumCausalKernel M hM U z|
        ∂(nativeMeasure M hM).prod (nativeMeasure M hM))
      atTop (𝓝 0) := by
  let μ := nativeMeasure M hM
  obtain ⟨N, hUsub, hcells_ev⟩ := eventually_window_cells_subset_stage M hM hUc
  let K : Set (FullTarget × FullTarget) := targetStage (N + 1) ×ˢ targetStage (N + 1)
  have hK_meas : MeasurableSet K :=
    (targetStage_measurable (N + 1)).prod (targetStage_measurable (N + 1))
  have hK_fin : (μ.prod μ) K ≠ ∞ := by
    rw [Measure.prod_prod, C2GlobalNativeSampling.nativeMeasure_stage]
    exact (ENNReal.mul_lt_top (stage_mass_lt_top M hM (N + 1))
      (stage_mass_lt_top M hM (N + 1))).ne
  let bound : FullTarget × FullTarget → ℝ := K.indicator (fun _ => (2 : ℝ))
  have hbound_int : Integrable bound (μ.prod μ) :=
    (integrableOn_const hK_fin).integrable_indicator hK_meas
  have hcont_int : Integrable (continuumCausalKernel M hM U) (μ.prod μ) :=
    continuumCausalKernel_integrable M hM hUm hUc
  have hF_meas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun z => |step M hM n U z - continuumCausalKernel M hM U z|) (μ.prod μ) :=
    Eventually.of_forall fun n => ((step_integrable M hM n U).sub hcont_int).abs.aestronglyMeasurable
  have hF_bound : ∀ᶠ n in atTop, ∀ᵐ z ∂(μ.prod μ),
      ‖|step M hM n U z - continuumCausalKernel M hM U z|‖ ≤ bound z := by
    filter_upwards [hcells_ev] with n hn
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hzK : z ∈ K
    · dsimp only [bound]
      rw [Set.indicator_of_mem hzK]
      have hst := step_nonneg_and_le_one M hM n U z
      have hck : 0 ≤ continuumCausalKernel M hM U z ∧ continuumCausalKernel M hM U z ≤ 1 := by
        unfold continuumCausalKernel; split_ifs <;> norm_num
      rw [abs_le]; constructor <;> linarith
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hzK]
      have hck0 : continuumCausalKernel M hM U z = 0 := by
        unfold continuumCausalKernel
        have hnotU : ¬(z.1 ∈ U ∧ z.2 ∈ U) := fun h => hzK ⟨hUsub h.1, hUsub h.2⟩
        simp [hnotU]
      have hst0 : step M hM n U z = 0 := by
        unfold step stepKernel
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hmem : z ∈ cell M hM n i ×ˢ cell M hM n j
        · rw [Set.indicator_of_mem hmem, density_endpoint_formula M hM n U hUconv i j]
          have hnot : ¬(site M hM n i ∈ U ∧ site M hM n j ∈ U) := fun h =>
            hzK ⟨hn i h.1 hmem.1, hn j h.2 hmem.2⟩
          simp [hnot]
        · exact Set.indicator_of_notMem hmem _
      rw [hck0, hst0, sub_self, abs_zero]
  -- Pointwise a.e. convergence outside the null set (diagonal ∪ frontier U strips ∪ causal frontier)
  have hbad_diag : ∀ᵐ z : FullTarget × FullTarget ∂(μ.prod μ), z.1 ≠ z.2 :=
    compl_mem_ae_iff.mpr (native_diagonal_measure_zero M hM)
  have hbad_U1 : ∀ᵐ z : FullTarget × FullTarget ∂(μ.prod μ), z.1 ∉ frontier U :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (compl_mem_ae_iff.mpr hUf)
  have hbad_U2 : ∀ᵐ z : FullTarget × FullTarget ∂(μ.prod μ), z.2 ∉ frontier U :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (compl_mem_ae_iff.mpr hUf)
  have hbad_caus : ∀ᵐ z : FullTarget × FullTarget ∂(μ.prod μ), z ∉ frontier (nativeCausalSet M hM) :=
    compl_mem_ae_iff.mpr (nativeCausal_frontier_measure_zero M hM)
  have hF_lim : ∀ᵐ z ∂(μ.prod μ),
      Tendsto (fun n => |step M hM n U z - continuumCausalKernel M hM U z|) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hbad_diag, hbad_U1, hbad_U2, hbad_caus] with z hne hU1 hU2 hcf
    rcases z with ⟨x, y⟩
    -- Define quantized representatives qx n, qy n (defaulting to x, y before entering targetStage n)
    let qx : ℕ → FullTarget := fun n =>
      if hx : x ∈ targetStage n then site M hM n (C2GlobalNativeSampling.label M hM n ⟨x, hx⟩) else x
    let qy : ℕ → FullTarget := fun n =>
      if hy : y ∈ targetStage n then site M hM n (C2GlobalNativeSampling.label M hM n ⟨y, hy⟩) else y
    have hqx_tend : Tendsto qx atTop (𝓝 x) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hmesh := (mesh_tendsto_zero M hM).eventually (gt_mem_nhds hε)
      have hev := (eventually_mem_targetStage x).and hmesh
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
      refine ⟨N0, fun n hn => ?_⟩
      rcases hN0 n hn with ⟨hxn, hmn⟩
      simp only [qx, dif_pos hxn]
      rw [dist_comm]
      exact (C2GlobalNativeSampling.quantizedPoint_close M hM n ⟨x, hxn⟩).trans
        (by linarith [C2GlobalNativeSampling.mesh_pos M hM n])
    have hqy_tend : Tendsto qy atTop (𝓝 y) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hmesh := (mesh_tendsto_zero M hM).eventually (gt_mem_nhds hε)
      have hev := (eventually_mem_targetStage y).and hmesh
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
      refine ⟨N0, fun n hn => ?_⟩
      rcases hN0 n hn with ⟨hyn, hmn⟩
      simp only [qy, dif_pos hyn]
      rw [dist_comm]
      exact (C2GlobalNativeSampling.quantizedPoint_close M hM n ⟨y, hyn⟩).trans
        (by linarith [C2GlobalNativeSampling.mesh_pos M hM n])
    have hq_pair_tend : Tendsto (fun n => (qx n, qy n)) atTop (𝓝 (x, y)) :=
      hqx_tend.prodMk_nhds hqy_tend
    have hev_U1 := eventually_mem_iff_of_not_frontier hU1 hqx_tend
    have hev_U2 := eventually_mem_iff_of_not_frontier hU2 hqy_tend
    have hev_caus := eventually_mem_iff_of_not_frontier hcf hq_pair_tend
    have hev_ne : ∀ᶠ n in atTop, qx n ≠ qy n := by
      have hd : 0 < dist x y := dist_pos.mpr hne
      filter_upwards [hqx_tend.eventually (Metric.ball_mem_nhds x (half_pos hd)),
        hqy_tend.eventually (Metric.ball_mem_nhds y (half_pos hd))] with n hnx hny heq
      have hdx : dist (qx n) x < dist x y / 2 := Metric.mem_ball.mp hnx
      have hdy : dist (qy n) y < dist x y / 2 := Metric.mem_ball.mp hny
      have htri : dist x y ≤ dist x (qx n) + dist (qy n) y := by
        rw [← heq]; exact dist_triangle x (qx n) y
      rw [dist_comm x (qx n)] at htri
      linarith
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_targetStage x, eventually_mem_targetStage y,
      hev_U1, hev_U2, hev_caus, hev_ne] with n hxn hyn hU1n hU2n hcn hnen
    let i := C2GlobalNativeSampling.label M hM n ⟨x, hxn⟩
    let j := C2GlobalNativeSampling.label M hM n ⟨y, hyn⟩
    have hxi : x ∈ cell M hM n i := ⟨⟨x, hxn⟩, rfl, rfl⟩
    have hyj : y ∈ cell M hM n j := ⟨⟨y, hyn⟩, rfl, rfl⟩
    have hqx_eq : qx n = site M hM n i := by simp only [qx, dif_pos hxn]; rfl
    have hqy_eq : qy n = site M hM n j := by simp only [qy, dif_pos hyn]; rfl
    have hij : i ≠ j := fun h => hnen (by rw [hqx_eq, hqy_eq, h])
    rw [step_eval_of_mem_cells M hM n U hxi hyj,
      density_endpoint_formula M hM n U hUconv i j]
    rw [hqx_eq] at hU1n
    rw [hqy_eq] at hU2n
    rw [hqx_eq, hqy_eq] at hcn
    have hiff : (i ≠ j ∧ NativeCausal M hM (site M hM n i) (site M hM n j) ∧
        site M hM n i ∈ U ∧ site M hM n j ∈ U) ↔
        (NativeCausal M hM x y ∧ x ∈ U ∧ y ∈ U) := by
      change (i ≠ j ∧ (site M hM n i, site M hM n j) ∈ nativeCausalSet M hM ∧
        site M hM n i ∈ U ∧ site M hM n j ∈ U) ↔
        ((x, y) ∈ nativeCausalSet M hM ∧ x ∈ U ∧ y ∈ U)
      tauto
    unfold continuumCausalKernel
    simp only [hiff, sub_self, abs_zero]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim

/-- A.e. eventual boundary-selector agreement for any disjoint measurable null-frontier
source and sink sets `S, T`. -/
theorem schwarzschild_selectors_ae_eventually (M : ℝ) (hM : 0 < M)
    (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hST : Disjoint S T)
    (hSf : nativeMeasure M hM (frontier S) = 0)
    (hTf : nativeMeasure M hM (frontier T) = 0) :
    ∀ᵐ x ∂nativeMeasure M hM, ∀ᶠ n in atTop,
      (x ∈ (selectedBoundary M hM n S T hST).sources ↔ x ∈ (continuumBoundary S T hSm hTm hST).sources) ∧
      (x ∈ (selectedBoundary M hM n S T hST).sinks ↔ x ∈ (continuumBoundary S T hSm hTm hST).sinks) := by
  filter_upwards [compl_mem_ae_iff.mpr hSf, compl_mem_ae_iff.mpr hTf] with x hxS hxT
  let qx : ℕ → FullTarget := fun n =>
    if hx : x ∈ targetStage n then site M hM n (C2GlobalNativeSampling.label M hM n ⟨x, hx⟩) else x
  have hqx_tend : Tendsto qx atTop (𝓝 x) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hmesh := (mesh_tendsto_zero M hM).eventually (gt_mem_nhds hε)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((eventually_mem_targetStage x).and hmesh)
    refine ⟨N0, fun n hn => ?_⟩
    rcases hN0 n hn with ⟨hxn, hmn⟩
    simp only [qx, dif_pos hxn]
    rw [dist_comm]
    exact (C2GlobalNativeSampling.quantizedPoint_close M hM n ⟨x, hxn⟩).trans
      (by linarith [C2GlobalNativeSampling.mesh_pos M hM n])
  filter_upwards [eventually_mem_targetStage x,
    eventually_mem_iff_of_not_frontier hxS hqx_tend,
    eventually_mem_iff_of_not_frontier hxT hqx_tend] with n hxn hSn hTn
  let i := C2GlobalNativeSampling.label M hM n ⟨x, hxn⟩
  have hxi : x ∈ cell M hM n i := ⟨⟨x, hxn⟩, rfl, rfl⟩
  have hqx_eq : qx n = site M hM n i := by simp only [qx, dif_pos hxn]; rfl
  rw [hqx_eq] at hSn hTn
  have hsrc : x ∈ (selectedBoundary M hM n S T hST).sources ↔ site M hM n i ∈ S := by
    change x ∈ (⋃ j ∈ (boundary M hM n S T hST).sources, cell M hM n j) ↔ _
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, hxj⟩
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (cell_disjoint M hM n hne) hxi hxj
      subst hij
      exact (Finset.mem_filter.mp hj).2
    · intro hiS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩, hxi⟩
  have hsnk : x ∈ (selectedBoundary M hM n S T hST).sinks ↔ site M hM n i ∈ T := by
    change x ∈ (⋃ j ∈ (boundary M hM n S T hST).sinks, cell M hM n j) ↔ _
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, hxj⟩
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (cell_disjoint M hM n hne) hxi hxj
      subst hij
      exact (Finset.mem_filter.mp hj).2
    · intro hiT
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩, hxi⟩
  exact ⟨hsrc.trans hSn, hsnk.trans hTn⟩

/-- Main Schwarzschild finite-to-continuum whole-path capacity convergence theorem
(`prop:stationary` (iv)): for every compactly contained, order-convex, measurable,
null-frontier window `U` and every disjoint measurable null-frontier source/sink
query `(S, T)`, the finite whole-path min-cut capacity `SchwarzschildCapacity.finiteMinimum`
converges to the continuum measurable-cut infimum `continuumMinimum` of
`continuumCausalKernel M hM U`, in the same spacetime-volume-squared units. -/
theorem schwarzschild_capacity_tendsto (M : ℝ) (hM : 0 < M)
    (U : Set FullTarget) (hUm : MeasurableSet U) (hUc : IsCompact (closure U))
    (hUconv : NativeOrderConvex M hM U) (hUf : nativeMeasure M hM (frontier U) = 0)
    (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hST : Disjoint S T)
    (hSf : nativeMeasure M hM (frontier S) = 0)
    (hTf : nativeMeasure M hM (frontier T) = 0) :
    Tendsto (fun n => finiteMinimum M hM n U S T hST) atTop
      (𝓝 (continuumMinimum (nativeMeasure M hM) (continuumCausalKernel M hM U)
        (continuumBoundary S T hSm hTm hST))) := by
  have heq : (fun n => finiteMinimum M hM n U S T hST) =
      fun n => continuumMinimum (nativeMeasure M hM) (step M hM n U)
        (selectedBoundary M hM n S T hST) := by
    funext n
    exact finiteMinimum_eq_all_measurable_step_infimum M hM n U S T hST
  rw [heq]
  exact continuumMinimum_tendsto_of_L1_and_selectors (nativeMeasure M hM)
    (fun n => step M hM n U) (continuumCausalKernel M hM U)
    (fun n => step_integrable M hM n U)
    (continuumCausalKernel_integrable M hM hUm hUc)
    (fun n => selectedBoundary M hM n S T hST)
    (continuumBoundary S T hSm hTm hST)
    (schwarzschild_L1_kernel_tendsto M hM U hUm hUc hUconv hUf)
    (schwarzschild_selectors_ae_eventually M hM S T hSm hTm hST hSf hTf)

end L1AndCapacityLimit

section CofinalWindowsAndNamedPatches

private theorem uv_null_to_nativeMeasure_zero (M : ℝ) (hM : 0 < M) {A : Set E2}
    (hA : (volume : Measure E2) A = 0) :
    nativeMeasure M hM {x : FullTarget | x.val.1 ∈ A} = 0 := by
  rw [C2GlobalNativeSampling.nativeMeasure_apply]
  have hsub : Subtype.val '' {x : FullTarget | x.val.1 ∈ A} ⊆ A ×ˢ (univ : Set Sphere) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, mem_univ _⟩
  apply measure_mono_null hsub
  rw [spacetimeMeasure]
  exact withDensity_absolutelyContinuous _ _ (by
    rw [Measure.prod_prod, hA, zero_mul])

private theorem uv_const_fst_volume_zero (c : ℝ) :
    (volume : Measure E2) {u : E2 | u 0 = c} = 0 := by
  have hmeas : MeasurableSet {u : E2 | u 0 = c} :=
    (isClosed_eq (angleProj 0).continuous continuous_const).measurableSet
  exact measure_zero_of_line_subsingleton (volume : Measure E2) hmeas
    (WithLp.toLp 2 ![1, 0]) fun u t₁ ht₁ t₂ ht₂ => by
      have h1 : u 0 + t₁ * 1 = c := ht₁
      have h2 : u 0 + t₂ * 1 = c := ht₂
      linarith

private theorem uv_const_snd_volume_zero (c : ℝ) :
    (volume : Measure E2) {u : E2 | u 1 = c} = 0 := by
  have hmeas : MeasurableSet {u : E2 | u 1 = c} :=
    (isClosed_eq (angleProj 1).continuous continuous_const).measurableSet
  exact measure_zero_of_line_subsingleton (volume : Measure E2) hmeas
    (WithLp.toLp 2 ![0, 1]) fun u t₁ ht₁ t₂ ht₂ => by
      have h1 : u 1 + t₁ * 1 = c := ht₁
      have h2 : u 1 + t₂ * 1 = c := ht₂
      linarith

private theorem uv_hyperbola_volume_zero {c : ℝ} (hc : c ≠ 0) :
    (volume : Measure E2) {u : E2 | u 0 * u 1 = c} = 0 := by
  have hmeas : MeasurableSet {u : E2 | u 0 * u 1 = c} :=
    (isClosed_eq ((angleProj 0).continuous.mul (angleProj 1).continuous) continuous_const).measurableSet
  exact measure_zero_of_line_subsingleton (volume : Measure E2) hmeas
    (WithLp.toLp 2 ![0, 1]) fun u t₁ ht₁ t₂ ht₂ => by
      have h1 : (u 0 + t₁ * 0) * (u 1 + t₁ * 1) = c := ht₁
      have h2 : (u 0 + t₂ * 0) * (u 1 + t₂ * 1) = c := ht₂
      simp only [mul_zero, add_zero, mul_one] at h1 h2
      have hu0 : u 0 ≠ 0 := fun h0 => hc (by rw [h0, zero_mul] at h1; exact h1.symm)
      have hdiff : u 0 * (t₁ - t₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu0)

/-- Every cofinal Kruskal exhaustion window `targetStage m` is causally order-convex
under `NativeCausal M hM`. -/
theorem targetStage_orderConvex (M : ℝ) (hM : 0 < M) (m : ℕ) :
    NativeOrderConvex M hM (targetStage m) := by
  intro x z y hx hy hxz hzy
  obtain ⟨hbox_x, hprod_x⟩ := (mem_stage_iff m x.val).mp hx
  obtain ⟨hbox_y, hprod_y⟩ := (mem_stage_iff m y.val).mp hy
  have hxz' := causal_coordinates hxz
  have hzy' := causal_coordinates hzy
  change z.val ∈ stage m
  apply (mem_stage_iff m z.val).mpr
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · have hx0 := abs_le.mp (hbox_x 0)
      have hy0 := abs_le.mp (hbox_y 0)
      exact abs_le.mpr ⟨hx0.1.trans hxz'.1, hzy'.1.trans hy0.2⟩
    · have hx1 := abs_le.mp (hbox_x 1)
      have hy1 := abs_le.mp (hbox_y 1)
      exact abs_le.mpr ⟨hx1.1.trans hxz'.2, hzy'.2.trans hy1.2⟩
  · by_cases hU : 0 ≤ fullTargetU z
    · by_cases hV : 0 ≤ fullTargetV z
      · have hle : fullTargetU z * fullTargetV z ≤ fullTargetU y * fullTargetV y :=
          mul_le_mul hzy'.1 hzy'.2 hV (hU.trans hzy'.1)
        exact hle.trans hprod_y
      · have hV' : fullTargetV z ≤ 0 := le_of_not_ge hV
        exact (mul_nonpos_of_nonneg_of_nonpos hU hV').trans (cutoff_nonneg m)
    · have hU' : fullTargetU z ≤ 0 := le_of_not_ge hU
      by_cases hV : 0 ≤ fullTargetV z
      · exact (mul_nonpos_of_nonpos_of_nonneg hU' hV).trans (cutoff_nonneg m)
      · have hV' : fullTargetV z ≤ 0 := le_of_not_ge hV
        have hle : (-fullTargetU z) * (-fullTargetV z) ≤ (-fullTargetU x) * (-fullTargetV x) :=
          mul_le_mul (neg_le_neg hxz'.1) (neg_le_neg hxz'.2)
            (neg_nonneg.mpr hV') (neg_nonneg.mpr (hxz'.1.trans hU'))
        have heq : fullTargetU z * fullTargetV z ≤ fullTargetU x * fullTargetV x := by
          linarith
        exact heq.trans hprod_x

/-- Every cofinal Kruskal exhaustion window `targetStage m` has exact zero-measure frontier. -/
theorem targetStage_frontier_measure_zero (M : ℝ) (hM : 0 < M) (m : ℕ) :
    nativeMeasure M hM (frontier (targetStage m)) = 0 := by
  let R : ℝ := (m : ℝ) + 1
  have hcut_pos : 0 < cutoff m := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp [cutoff]
    have h1 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  let B : Set E2 :=
    {u : E2 | u 0 = R} ∪ {u : E2 | u 0 = -R} ∪
    {u : E2 | u 1 = R} ∪ {u : E2 | u 1 = -R} ∪
    {u : E2 | u 0 * u 1 = cutoff m}
  have hB_null : (volume : Measure E2) B = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_
    · exact uv_const_fst_volume_zero R
    · exact uv_const_fst_volume_zero (-R)
    · exact uv_const_snd_volume_zero R
    · exact uv_const_snd_volume_zero (-R)
    · exact uv_hyperbola_volume_zero hcut_pos.ne'
  have hcore_int : (Subtype.val : FullTarget → ProductSpace) ⁻¹' core m ⊆ interior (targetStage m) := by
    have hopen : IsOpen ((Subtype.val : FullTarget → ProductSpace) ⁻¹' core m) :=
      (core_open m).preimage continuous_subtype_val
    exact hopen.subset_interior_iff.mpr fun x hx => core_subset_stage m hx
  have hsub : frontier (targetStage m) ⊆ {x : FullTarget | x.val.1 ∈ B} := by
    intro x hx
    have hx_mem : x ∈ targetStage m := (targetStage_compact m).isClosed.closure_eq ▸ hx.1
    have hx_not_core : x.val ∉ core m := fun hc => hx.2 (hcore_int hc)
    obtain ⟨hbox, hprod⟩ := (mem_stage_iff m x.val).mp hx_mem
    have h0 : |x.val.1 0| ≤ R := hbox 0
    have h1 : |x.val.1 1| ≤ R := hbox 1
    by_cases h0eq : |x.val.1 0| = R
    · rcases eq_or_eq_neg_of_abs_eq h0eq with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · by_cases h1eq : |x.val.1 1| = R
      · rcases eq_or_eq_neg_of_abs_eq h1eq with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
      · have h0lt : |x.val.1 0| < R := lt_of_le_of_ne h0 h0eq
        have h1lt : |x.val.1 1| < R := lt_of_le_of_ne h1 h1eq
        have hpeq : x.val.1 0 * x.val.1 1 = cutoff m := by
          by_contra hne
          exact hx_not_core ⟨h0lt, h1lt, lt_of_le_of_ne hprod hne⟩
        exact Or.inr hpeq
  exact measure_mono_null hsub (uv_null_to_nativeMeasure_zero M hM hB_null)

/-- Every named Schwarzschild stationary patch (`U_ext`, `U_infall δ`, `U_rad`) has
exact zero-measure frontier under `nativeMeasure M hM`. -/
theorem region_frontier_measure_zero (M : ℝ) (hM : 0 < M) (δ : ℝ) (p : PatchName) :
    nativeMeasure M hM (frontier (region δ p)) = 0 := by
  cases p with
  | ext =>
    let B : Set E2 := {u : E2 | u 0 = 0} ∪ {u : E2 | u 1 = 0}
    have hB_null : (volume : Measure E2) B = 0 :=
      measure_union_null (uv_const_fst_volume_zero 0) (uv_const_snd_volume_zero 0)
    have hsub : frontier U_ext ⊆ {x : FullTarget | x.val.1 ∈ B} := by
      intro x hx
      have hcl : fullTargetU x * fullTargetV x ≤ 0 := by
        have hclosed : IsClosed {y : FullTarget | fullTargetU y * fullTargetV y ≤ 0} :=
          isClosed_le (continuous_fullTargetU.mul continuous_fullTargetV) continuous_const
        have hsub_cl : closure U_ext ⊆ {y : FullTarget | fullTargetU y * fullTargetV y ≤ 0} :=
          closure_minimal (fun y (hy : fullTargetU y * fullTargetV y < 0) => le_of_lt hy) hclosed
        exact hsub_cl hx.1
      have hnot_lt : ¬(fullTargetU x * fullTargetV x < 0) := by
        intro hlt
        exact hx.2 (ext_open.interior_eq.symm ▸ hlt)
      have heq : fullTargetU x * fullTargetV x = 0 := le_antisymm hcl (le_of_not_gt hnot_lt)
      exact mul_eq_zero.mp heq
    exact measure_mono_null hsub (uv_null_to_nativeMeasure_zero M hM hB_null)
  | infall =>
    let B : Set E2 := {u : E2 | u 0 = -δ} ∪ {u : E2 | u 1 = -δ}
    have hB_null : (volume : Measure E2) B = 0 :=
      measure_union_null (uv_const_fst_volume_zero (-δ)) (uv_const_snd_volume_zero (-δ))
    have hsub : frontier (U_infall δ) ⊆ {x : FullTarget | x.val.1 ∈ B} := by
      intro x hx
      have hcl : -δ ≤ fullTargetU x ∧ -δ ≤ fullTargetV x := by
        have hclosed : IsClosed {y : FullTarget | -δ ≤ fullTargetU y ∧ -δ ≤ fullTargetV y} :=
          (isClosed_le continuous_const continuous_fullTargetU).inter
            (isClosed_le continuous_const continuous_fullTargetV)
        have hsub_cl : closure (U_infall δ) ⊆
            {y : FullTarget | -δ ≤ fullTargetU y ∧ -δ ≤ fullTargetV y} :=
          closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) hclosed
        exact hsub_cl hx.1
      have hnot_in : ¬(-δ < fullTargetU x ∧ -δ < fullTargetV x) := by
        intro hlt
        exact hx.2 ((infall_open δ).interior_eq.symm ▸ hlt)
      by_cases hU : fullTargetU x = -δ
      · exact Or.inl hU
      · right
        by_contra hV
        exact hnot_in ⟨lt_of_le_of_ne hcl.1 (Ne.symm hU), lt_of_le_of_ne hcl.2 (Ne.symm hV)⟩
    exact measure_mono_null hsub (uv_null_to_nativeMeasure_zero M hM hB_null)
  | rad =>
    let B : Set E2 := {u : E2 | u 0 = 0} ∪ {u : E2 | u 1 = 0}
    have hB_null : (volume : Measure E2) B = 0 :=
      measure_union_null (uv_const_fst_volume_zero 0) (uv_const_snd_volume_zero 0)
    have hsub : frontier U_rad ⊆ {x : FullTarget | x.val.1 ∈ B} := by
      intro x hx
      rw [rad_frontier] at hx
      rcases hx with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    exact measure_mono_null hsub (uv_null_to_nativeMeasure_zero M hM hB_null)

/-- Cofinal Kruskal window capacity convergence (`prop:stationary` (iv)):
for every cofinal compact exhaustion window `targetStage m` and every disjoint measurable
null-frontier source/sink query `(S, T)`, the finite whole-path min-cut capacity converges
to the continuum causal-kernel cut infimum. -/
theorem schwarzschild_cofinal_window_capacity_tendsto (M : ℝ) (hM : 0 < M) (m : ℕ)
    (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hST : Disjoint S T)
    (hSf : nativeMeasure M hM (frontier S) = 0)
    (hTf : nativeMeasure M hM (frontier T) = 0) :
    Tendsto (fun n => finiteMinimum M hM n (targetStage m) S T hST) atTop
      (𝓝 (continuumMinimum (nativeMeasure M hM) (continuumCausalKernel M hM (targetStage m))
        (continuumBoundary S T hSm hTm hST))) :=
  schwarzschild_capacity_tendsto M hM (targetStage m)
    (targetStage_measurable m)
    (by rw [(targetStage_compact m).isClosed.closure_eq]; exact targetStage_compact m)
    (targetStage_orderConvex M hM m)
    (targetStage_frontier_measure_zero M hM m)
    S T hSm hTm hST hSf hTf

/-- Truncated named-patch capacity convergence (`prop:stationary` (iv)):
for every named stationary patch `region δ p` (`U_ext`, `U_infall δ`, `U_rad`) truncated
to any cofinal exhaustion stage `targetStage m`, and every disjoint measurable null-frontier
query `(S, T)`, the finite whole-path min-cut capacity converges to the continuum infimum. -/
theorem schwarzschild_named_patch_window_capacity_tendsto (M : ℝ) (hM : 0 < M)
    (δ : ℝ) (p : PatchName) (m : ℕ)
    (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hST : Disjoint S T)
    (hSf : nativeMeasure M hM (frontier S) = 0)
    (hTf : nativeMeasure M hM (frontier T) = 0) :
    Tendsto (fun n => finiteMinimum M hM n (region δ p ∩ targetStage m) S T hST) atTop
      (𝓝 (continuumMinimum (nativeMeasure M hM)
        (continuumCausalKernel M hM (region δ p ∩ targetStage m))
        (continuumBoundary S T hSm hTm hST))) := by
  have hUm : MeasurableSet (region δ p ∩ targetStage m) :=
    (region_measurable δ p).inter (targetStage_measurable m)
  have hUc : IsCompact (closure (region δ p ∩ targetStage m)) :=
    (targetStage_compact m).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right (targetStage_compact m).isClosed)
  have hUconv : NativeOrderConvex M hM (region δ p ∩ targetStage m) := by
    intro x z y hx hy hxz hzy
    exact ⟨region_orderConvex M hM δ p hx.1 hy.1 hxz hzy,
      targetStage_orderConvex M hM m hx.2 hy.2 hxz hzy⟩
  have hUf : nativeMeasure M hM (frontier (region δ p ∩ targetStage m)) = 0 := by
    apply measure_mono_null (frontier_inter_subset (region δ p) (targetStage m))
    exact measure_union_null
      (measure_mono_null inter_subset_left (region_frontier_measure_zero M hM δ p))
      (measure_mono_null inter_subset_right (targetStage_frontier_measure_zero M hM m))
  exact schwarzschild_capacity_tendsto M hM (region δ p ∩ targetStage m)
    hUm hUc hUconv hUf S T hSm hTm hST hSf hTf

end CofinalWindowsAndNamedPatches

section LocalCofinalWindows

/-- Local open double-cone window around `x₀ : FullTarget` with angular speed slope `K > 0`
and null-coordinate half-width `δ > 0`. Works uniformly at every point of `FullTarget`,
including horizons, the bifurcation sphere, and both sphere poles. -/
def minkCone (x₀ : FullTarget) (K δ : ℝ) : Set FullTarget :=
  {y : FullTarget |
    fullTargetU x₀ - δ < fullTargetU y ∧ fullTargetU y < fullTargetU x₀ + δ ∧
    fullTargetV x₀ - δ < fullTargetV y ∧ fullTargetV y < fullTargetV x₀ + δ ∧
    ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ <
      K * ((fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ)) ∧
    ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ <
      K * ((fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y))}

theorem minkCone_open (x₀ : FullTarget) (K δ : ℝ) : IsOpen (minkCone x₀ K δ) := by
  have hU : Continuous fullTargetU := continuous_fullTargetU
  have hV : Continuous fullTargetV := continuous_fullTargetV
  have hτ : Continuous (fun y : FullTarget => fullTargetU y + fullTargetV y) := hU.add hV
  have hS : Continuous (fun y : FullTarget => ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖) :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
      continuous_const).norm
  have h1 : IsOpen {y : FullTarget | fullTargetU x₀ - δ < fullTargetU y} :=
    isOpen_lt continuous_const hU
  have h2 : IsOpen {y : FullTarget | fullTargetU y < fullTargetU x₀ + δ} :=
    isOpen_lt hU continuous_const
  have h3 : IsOpen {y : FullTarget | fullTargetV x₀ - δ < fullTargetV y} :=
    isOpen_lt continuous_const hV
  have h4 : IsOpen {y : FullTarget | fullTargetV y < fullTargetV x₀ + δ} :=
    isOpen_lt hV continuous_const
  have h5 : IsOpen {y : FullTarget | ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ <
      K * ((fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ))} :=
    isOpen_lt hS (continuous_const.mul (hτ.sub continuous_const))
  have h6 : IsOpen {y : FullTarget | ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ <
      K * ((fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y))} :=
    isOpen_lt hS (continuous_const.mul (continuous_const.sub hτ))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem mem_minkCone_self (x₀ : FullTarget) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    x₀ ∈ minkCone x₀ K δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
    simp only [sub_self, norm_zero] <;> nlinarith

/-- Pointwise angular speed bound for any future-causal tangent vector:
if `productC / 2 ≤ (K * productRadius)^2` with `0 ≤ K`, then `‖u.2‖ ≤ K * (u.1 0 + u.1 1)`. -/
private theorem productFuture_angular_speed_le (M : ℝ) (hM : 0 < M)
    {x : ProductSpace} (hx : x ∈ productDomain) {u : Fiber x}
    (hu : ProductFuture M hM x u) {K : ℝ} (hK : 0 ≤ K)
    (hbound : productC M hM x / 2 ≤ (K * productRadius M hM x) ^ 2) :
    ‖(u.2 : E3)‖ ≤ K * (u.1 0 + u.1 1) := by
  obtain ⟨hu0, hu1, henergy⟩ := (productFuture_iff_null_coordinates M hM x hx u).mp hu
  rw [round_positive] at henergy
  have hr_pos : 0 < productRadius M hM x := productRadius_positive M hM hx
  have hamgm : 2 * u.1 0 * u.1 1 ≤ (u.1 0 + u.1 1) ^ 2 / 2 := by
    nlinarith [sq_nonneg (u.1 0 - u.1 1)]
  have hC_pos : 0 < productC M hM x := productC_positive M hM hx
  have hstep1 : (productRadius M hM x) ^ 2 * ‖(u.2 : E3)‖ ^ 2 ≤
      (productC M hM x / 2) * (u.1 0 + u.1 1) ^ 2 := by
    change (productRadius M hM x) ^ 2 * ‖(u.2 : E3)‖ ^ 2 ≤ _ at henergy
    have h1 : 2 * productC M hM x * u.1 0 * u.1 1 =
        productC M hM x * (2 * u.1 0 * u.1 1) := by ring
    rw [h1] at henergy
    have h2 : productC M hM x * (2 * u.1 0 * u.1 1) ≤
        productC M hM x * ((u.1 0 + u.1 1) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hamgm hC_pos.le
    have h3 : productC M hM x * ((u.1 0 + u.1 1) ^ 2 / 2) =
        (productC M hM x / 2) * (u.1 0 + u.1 1) ^ 2 := by ring
    linarith
  have hstep2 : (productC M hM x / 2) * (u.1 0 + u.1 1) ^ 2 ≤
      (K * productRadius M hM x) ^ 2 * (u.1 0 + u.1 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  have hsq : (productRadius M hM x) ^ 2 * ‖(u.2 : E3)‖ ^ 2 ≤
      (productRadius M hM x) ^ 2 * (K * (u.1 0 + u.1 1)) ^ 2 := by
    have hrhs : (K * productRadius M hM x) ^ 2 * (u.1 0 + u.1 1) ^ 2 =
        (productRadius M hM x) ^ 2 * (K * (u.1 0 + u.1 1)) ^ 2 := by ring
    linarith
  have hnorm_sq : ‖(u.2 : E3)‖ ^ 2 ≤ (K * (u.1 0 + u.1 1)) ^ 2 :=
    le_of_mul_le_mul_left hsq (sq_pos_of_pos hr_pos)
  have hrhs_nn : 0 ≤ K * (u.1 0 + u.1 1) := mul_nonneg hK (add_nonneg hu0 hu1)
  nlinarith [norm_nonneg (u.2 : E3)]

/-- Integrated angular chord bound along any `NativeFutureArc` whose trace obeys the
local speed ceiling `K`. -/
private theorem nativeFutureArc_angular_chord_le (M : ℝ) (hM : 0 < M)
    (c : NativeFutureArc M hM) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      productC M hM (c.curve t) / 2 ≤ (K * productRadius M hM (c.curve t)) ^ 2) :
    ‖((c.curve 1).2 : E3) - ((c.curve 0).2 : E3)‖ ≤
      K * (((c.curve 1).1 0 + (c.curve 1).1 1) - ((c.curve 0).1 0 + (c.curve 0).1 1)) := by
  let w : E3 := ((c.curve 1).2 : E3) - ((c.curve 0).2 : E3)
  by_cases hw : w = 0
  · rw [show ((c.curve 1).2 : E3) - ((c.curve 0).2 : E3) = w from rfl, hw, norm_zero]
    have h0 : c.curve 0 ∈ productDomain := c.inside 0 ⟨le_rfl, zero_le_one⟩
    have h1 : c.curve 1 ∈ productDomain := c.inside 1 ⟨zero_le_one, le_rfl⟩
    have hcaus : NativeCausal M hM ⟨c.curve 0, h0⟩ ⟨c.curve 1, h1⟩ :=
      nativeCausal_of_arc c rfl rfl
    have hcoord := causal_coordinates hcaus
    dsimp only [fullTargetU, fullTargetV] at hcoord
    exact mul_nonneg hK (by linarith [hcoord.1, hcoord.2])
  · let e : E3 := (‖w‖)⁻¹ • w
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    let φ : ℝ → ℝ := fun t =>
      inner ℝ e ((c.curve t).2 : E3) - K * ((c.curve t).1 0 + (c.curve t).1 1)
    let φ' : ℝ → ℝ := fun t =>
      inner ℝ e ((c.velocity t).2 : E3) - K * ((c.velocity t).1 0 + (c.velocity t).1 1)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => inner ℝ e ((c.curve s).2 : E3))
          (inner ℝ e ((c.velocity t).2 : E3)) t :=
        ((innerSL ℝ e).hasFDerivAt).comp_hasDerivAt t (c.derivativeAngular t ht)
      have h2 : HasDerivAt (fun s => K * ((c.curve s).1 0 + (c.curve s).1 1))
          (K * ((c.velocity t).1 0 + (c.velocity t).1 1)) t :=
        ((c.derivativeU t ht).add (c.derivativeV t ht)).const_mul K
      exact h1.sub h2
    have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hnonpos : ∀ t ∈ interior (Icc (0 : ℝ) 1), φ' t ≤ 0 := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hcs : inner ℝ e ((c.velocity t).2 : E3) ≤ ‖((c.velocity t).2 : E3)‖ := by
        calc inner ℝ e ((c.velocity t).2 : E3)
            ≤ ‖e‖ * ‖((c.velocity t).2 : E3)‖ := real_inner_le_norm e _
          _ = ‖((c.velocity t).2 : E3)‖ := by rw [he_norm, one_mul]
      have hsp := productFuture_angular_speed_le M hM (c.inside t ht') (c.future t ht') hK (hbound t ht')
      dsimp only [φ']
      linarith
    have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) hnonpos
    have hle : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hinner : inner ℝ e w = ‖w‖ := by
      dsimp only [e]
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp [norm_ne_zero_iff.mpr hw]
    have hsub : inner ℝ e ((c.curve 1).2 : E3) - inner ℝ e ((c.curve 0).2 : E3) = ‖w‖ := by
      rw [← inner_sub_right]
      exact hinner
    dsimp only [φ] at hle
    linarith

/-- Integrated angular chord bound along any `NativeCausal` chain whose endpoints lie in
a UV-box obeying the local speed ceiling `K`. -/
private theorem nativeCausal_angular_chord_le (M : ℝ) (hM : 0 < M)
    {U₀ V₀ δ K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z : FullTarget,
      |fullTargetU z - U₀| ≤ δ → |fullTargetV z - V₀| ≤ δ →
      productC M hM z.val / 2 ≤ (K * productRadius M hM z.val) ^ 2)
    {x y : FullTarget}
    (hxU : |fullTargetU x - U₀| ≤ δ) (hxV : |fullTargetV x - V₀| ≤ δ)
    (hyU : |fullTargetU y - U₀| ≤ δ) (hyV : |fullTargetV y - V₀| ≤ δ)
    (hxy : NativeCausal M hM x y) :
    ‖(y.val.2 : E3) - (x.val.2 : E3)‖ ≤
      K * ((fullTargetU y + fullTargetV y) - (fullTargetU x + fullTargetV x)) := by
  induction hxy using Relation.ReflTransGen.trans_induction_on with
  | refl a =>
    simp
  | single h =>
    rcases h with ⟨c, hcx, hcy⟩
    have hbox : ∀ t ∈ Icc (0 : ℝ) 1,
        productC M hM (c.curve t) / 2 ≤ (K * productRadius M hM (c.curve t)) ^ 2 := by
      intro t ht
      let z : FullTarget := ⟨c.curve t, c.inside t ht⟩
      have hbet := SchwarzschildCapacity.arc_between c hcx hcy ht (z := z) rfl
      have hxz := causal_coordinates hbet.1
      have hzy := causal_coordinates hbet.2
      have hzU : |fullTargetU z - U₀| ≤ δ := by
        rw [abs_le] at hxU hyU ⊢
        constructor <;> linarith [hxz.1, hzy.1]
      have hzV : |fullTargetV z - V₀| ≤ δ := by
        rw [abs_le] at hxV hyV ⊢
        constructor <;> linarith [hxz.2, hzy.2]
      exact hbound z hzU hzV
    have hch := nativeFutureArc_angular_chord_le M hM c hK hbox
    rw [hcx, hcy] at hch
    exact hch
  | trans h1 h2 ih1 ih2 =>
    rename_i a b c
    have h1c := causal_coordinates h1
    have h2c := causal_coordinates h2
    have hbU : |fullTargetU b - U₀| ≤ δ := by
      rw [abs_le] at hxU hyU ⊢
      constructor <;> linarith [h1c.1, h2c.1]
    have hbV : |fullTargetV b - V₀| ≤ δ := by
      rw [abs_le] at hxV hyV ⊢
      constructor <;> linarith [h1c.2, h2c.2]
    have htri : ‖(c.val.2 : E3) - (a.val.2 : E3)‖ ≤
        ‖(b.val.2 : E3) - (a.val.2 : E3)‖ + ‖(c.val.2 : E3) - (b.val.2 : E3)‖ := by
      have heq : (c.val.2 : E3) - (a.val.2 : E3) =
          ((b.val.2 : E3) - (a.val.2 : E3)) + ((c.val.2 : E3) - (b.val.2 : E3)) := by abel
      rw [heq]
      exact norm_add_le _ _
    have hstep1 := ih1 hxU hxV hbU hbV
    have hstep2 := ih2 hbU hbV hyU hyV
    linarith

/-- Every `minkCone x₀ K δ` whose speed slope `K` dominates the metric angular speed on the
surrounding UV-box is genuinely `NativeOrderConvex M hM`. -/
theorem minkCone_orderConvex (M : ℝ) (hM : 0 < M) (x₀ : FullTarget) {K δ : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z : FullTarget,
      |fullTargetU z - fullTargetU x₀| ≤ δ → |fullTargetV z - fullTargetV x₀| ≤ δ →
      productC M hM z.val / 2 ≤ (K * productRadius M hM z.val) ^ 2) :
    NativeOrderConvex M hM (minkCone x₀ K δ) := by
  intro x z y hx hy hxz hzy
  have hxz' := causal_coordinates hxz
  have hzy' := causal_coordinates hzy
  have hxU : |fullTargetU x - fullTargetU x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
  have hxV : |fullTargetV x - fullTargetV x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2.1]⟩
  have hyU : |fullTargetU y - fullTargetU x₀| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2.1]⟩
  have hyV : |fullTargetV y - fullTargetV x₀| ≤ δ := abs_le.mpr ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2.1]⟩
  have hzU : |fullTargetU z - fullTargetU x₀| ≤ δ := by
    rw [abs_le] at hxU hyU ⊢; constructor <;> linarith [hxz'.1, hzy'.1]
  have hzV : |fullTargetV z - fullTargetV x₀| ≤ δ := by
    rw [abs_le] at hxV hyV ⊢; constructor <;> linarith [hxz'.2, hzy'.2]
  have hch1 := nativeCausal_angular_chord_le M hM hK hbound hxU hxV hzU hzV hxz
  have hch2 := nativeCausal_angular_chord_le M hM hK hbound hzU hzV hyU hyV hzy
  have htri1 : ‖(z.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
      ‖(x.val.2 : E3) - (x₀.val.2 : E3)‖ + ‖(z.val.2 : E3) - (x.val.2 : E3)‖ := by
    have heq : (z.val.2 : E3) - (x₀.val.2 : E3) =
        ((x.val.2 : E3) - (x₀.val.2 : E3)) + ((z.val.2 : E3) - (x.val.2 : E3)) := by abel
    rw [heq]; exact norm_add_le _ _
  have htri2 : ‖(z.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
      ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ + ‖(y.val.2 : E3) - (z.val.2 : E3)‖ := by
    have heq : (z.val.2 : E3) - (x₀.val.2 : E3) =
        ((y.val.2 : E3) - (x₀.val.2 : E3)) - ((y.val.2 : E3) - (z.val.2 : E3)) := by abel
    rw [heq]; exact norm_sub_le _ _
  refine ⟨by linarith [hx.1, hxz'.1], by linarith [hy.2.1, hzy'.1],
    by linarith [hx.2.2.1, hxz'.2], by linarith [hy.2.2.2.1, hzy'.2], ?_, ?_⟩
  · linarith [hx.2.2.2.2.1]
  · linarith [hy.2.2.2.2.2]

/-- Any hypersurface `{x | U(x) + V(x) = f(x.val.2)}` for a continuous `f : Sphere → ℝ`
has exact zero `nativeMeasure M hM` measure by Tonelli on `E2 × Sphere`. -/
private theorem uv_sum_eq_fn_measure_zero (M : ℝ) (hM : 0 < M)
    (f : Sphere → ℝ) (hf : Continuous f) :
    nativeMeasure M hM {x : FullTarget | fullTargetU x + fullTargetV x = f x.val.2} = 0 := by
  let A : Set ProductSpace := {x : ProductSpace | x.1 0 + x.1 1 = f x.2}
  have hA_meas : MeasurableSet A :=
    (isClosed_eq (((angleProj 0).continuous.comp continuous_fst).add
      ((angleProj 1).continuous.comp continuous_fst)) (hf.comp continuous_snd)).measurableSet
  have hsub : Subtype.val '' {x : FullTarget | fullTargetU x + fullTargetV x = f x.val.2} ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  rw [C2GlobalNativeSampling.nativeMeasure_apply]
  apply measure_mono_null hsub
  rw [spacetimeMeasure]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.prod_apply_symm hA_meas]
  have hslice (q : Sphere) : (volume : Measure E2) ((fun u : E2 => (u, q)) ⁻¹' A) = 0 := by
    have hsm : MeasurableSet ((fun u : E2 => (u, q)) ⁻¹' A) :=
      hA_meas.preimage (continuous_id.prodMk continuous_const).measurable
    exact measure_zero_of_line_subsingleton (volume : Measure E2) hsm (WithLp.toLp 2 ![1, 0])
      fun u t₁ ht₁ t₂ ht₂ => by
        have h1 : (u 0 + t₁ * 1) + (u 1 + t₁ * 0) = f q := ht₁
        have h2 : (u 0 + t₂ * 1) + (u 1 + t₂ * 0) = f q := ht₂
        linarith
  simp_rw [hslice]
  exact lintegral_zero

/-- Every local double-cone window `minkCone x₀ K δ` (`K > 0`) has exact zero-measure frontier. -/
theorem minkCone_frontier_measure_zero (M : ℝ) (hM : 0 < M)
    (x₀ : FullTarget) {K δ : ℝ} (hK : 0 < K) :
    nativeMeasure M hM (frontier (minkCone x₀ K δ)) = 0 := by
  let f1 : Sphere → ℝ := fun q =>
    (fullTargetU x₀ + fullTargetV x₀ - 2 * δ) + ‖(q : E3) - (x₀.val.2 : E3)‖ / K
  let f2 : Sphere → ℝ := fun q =>
    (fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - ‖(q : E3) - (x₀.val.2 : E3)‖ / K
  have hf1_cont : Continuous f1 :=
    continuous_const.add (((continuous_subtype_val.sub continuous_const).norm).div_const K)
  have hf2_cont : Continuous f2 :=
    continuous_const.sub (((continuous_subtype_val.sub continuous_const).norm).div_const K)
  let B_uv : Set E2 :=
    {u : E2 | u 0 = fullTargetU x₀ - δ} ∪ {u : E2 | u 0 = fullTargetU x₀ + δ} ∪
    {u : E2 | u 1 = fullTargetV x₀ - δ} ∪ {u : E2 | u 1 = fullTargetV x₀ + δ}
  have hBuv_null : (volume : Measure E2) B_uv = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (uv_const_fst_volume_zero _) (uv_const_fst_volume_zero _))
      (uv_const_snd_volume_zero _)) (uv_const_snd_volume_zero _)
  let S_cone : Set FullTarget :=
    {x : FullTarget | x.val.1 ∈ B_uv} ∪
    {x : FullTarget | fullTargetU x + fullTargetV x = f1 x.val.2} ∪
    {x : FullTarget | fullTargetU x + fullTargetV x = f2 x.val.2}
  have hS_null : nativeMeasure M hM S_cone = 0 :=
    measure_union_null (measure_union_null
      (uv_null_to_nativeMeasure_zero M hM hBuv_null)
      (uv_sum_eq_fn_measure_zero M hM f1 hf1_cont))
      (uv_sum_eq_fn_measure_zero M hM f2 hf2_cont)
  have hcl_sub : closure (minkCone x₀ K δ) ⊆
      {y : FullTarget |
        fullTargetU x₀ - δ ≤ fullTargetU y ∧ fullTargetU y ≤ fullTargetU x₀ + δ ∧
        fullTargetV x₀ - δ ≤ fullTargetV y ∧ fullTargetV y ≤ fullTargetV x₀ + δ ∧
        ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
          K * ((fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ)) ∧
        ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
          K * ((fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y))} := by
    have hU : Continuous fullTargetU := continuous_fullTargetU
    have hV : Continuous fullTargetV := continuous_fullTargetV
    have hτ : Continuous (fun y : FullTarget => fullTargetU y + fullTargetV y) := hU.add hV
    have hS : Continuous (fun y : FullTarget => ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖) :=
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
        continuous_const).norm
    have hclosed : IsClosed {y : FullTarget |
        fullTargetU x₀ - δ ≤ fullTargetU y ∧ fullTargetU y ≤ fullTargetU x₀ + δ ∧
        fullTargetV x₀ - δ ≤ fullTargetV y ∧ fullTargetV y ≤ fullTargetV x₀ + δ ∧
        ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
          K * ((fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ)) ∧
        ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤
          K * ((fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y))} :=
      (isClosed_le continuous_const hU).inter
        ((isClosed_le hU continuous_const).inter
          ((isClosed_le continuous_const hV).inter
            ((isClosed_le hV continuous_const).inter
              ((isClosed_le hS (continuous_const.mul (hτ.sub continuous_const))).inter
                (isClosed_le hS (continuous_const.mul (continuous_const.sub hτ)))))))
    exact closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.1.le,
      hy.2.2.2.2.1.le, hy.2.2.2.2.2.le⟩) hclosed
  have hsub : frontier (minkCone x₀ K δ) ⊆ S_cone := by
    intro y hy
    have hcl := hcl_sub hy.1
    have hnot_in : y ∉ minkCone x₀ K δ := by
      intro hin
      exact hy.2 ((minkCone_open x₀ K δ).interior_eq.symm ▸ hin)
    by_cases h1 : fullTargetU y = fullTargetU x₀ - δ
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · by_cases h2 : fullTargetU y = fullTargetU x₀ + δ
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · by_cases h3 : fullTargetV y = fullTargetV x₀ - δ
        · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
        · by_cases h4 : fullTargetV y = fullTargetV x₀ + δ
          · exact Or.inl (Or.inl (Or.inr h4))
          · by_cases h5 : ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ =
                K * ((fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ))
            · apply Or.inl; apply Or.inr
              change fullTargetU y + fullTargetV y = f1 y.val.2
              dsimp only [f1]
              have hdiv : ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ / K =
                  (fullTargetU y + fullTargetV y) - (fullTargetU x₀ + fullTargetV x₀ - 2 * δ) := by
                rw [h5, mul_div_cancel_left₀ _ hK.ne']
              linarith
            · apply Or.inr
              change fullTargetU y + fullTargetV y = f2 y.val.2
              dsimp only [f2]
              have h6 : ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ =
                  K * ((fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y)) := by
                by_contra h6ne
                exact hnot_in ⟨lt_of_le_of_ne hcl.1 (Ne.symm h1),
                  lt_of_le_of_ne hcl.2.1 h2,
                  lt_of_le_of_ne hcl.2.2.1 (Ne.symm h3),
                  lt_of_le_of_ne hcl.2.2.2.1 h4,
                  lt_of_le_of_ne hcl.2.2.2.2.1 h5,
                  lt_of_le_of_ne hcl.2.2.2.2.2 h6ne⟩
              have hdiv : ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ / K =
                  (fullTargetU x₀ + fullTargetV x₀ + 2 * δ) - (fullTargetU y + fullTargetV y) := by
                rw [h6, mul_div_cancel_left₀ _ hK.ne']
              linarith
  exact measure_mono_null hsub hS_null

/-- Local cofinal admissible-window existence and capacity convergence (`prop:stationary` (iv)):
for every point `x₀ : FullTarget` (including horizons, the bifurcation sphere, and both poles)
and every open neighborhood `E` of `x₀` (including proper angular caps), there exists an open,
precompact, causally order-convex, null-frontier window `U` with `x₀ ∈ U` and `closure U ⊆ E`
on which the finite whole-path min-cut capacity converges to the continuum causal-kernel infimum
for every disjoint measurable null-frontier source/sink query `(S, T)`. -/
theorem exists_local_admissible_window (M : ℝ) (hM : 0 < M)
    (x₀ : FullTarget) {E : Set FullTarget} (hE : IsOpen E) (hxE : x₀ ∈ E) :
    ∃ U : Set FullTarget,
      IsOpen U ∧ x₀ ∈ U ∧ closure U ⊆ E ∧ IsCompact (closure U) ∧
      NativeOrderConvex M hM U ∧ nativeMeasure M hM (frontier U) = 0 ∧
      ∀ (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
        (hST : Disjoint S T)
        (_hSf : nativeMeasure M hM (frontier S) = 0)
        (_hTf : nativeMeasure M hM (frontier T) = 0),
        Tendsto (fun n => finiteMinimum M hM n U S T hST) atTop
          (𝓝 (continuumMinimum (nativeMeasure M hM) (continuumCausalKernel M hM U)
            (continuumBoundary S T hSm hTm hST))) := by
  -- 1. Choose a closed UV-ball inside uvDomain around x₀.val.1
  obtain ⟨r₁, hr₁, hball_uv⟩ := Metric.isOpen_iff.mp uvDomain_open x₀.val.1 x₀.property
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hcb_sub : closedBall x₀.val.1 r₀ ⊆ uvDomain :=
    (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith : r₀ < r₁)).trans hball_uv
  have hcb_comp : IsCompact (closedBall x₀.val.1 r₀) := isCompact_closedBall _ _
  -- 2. Bound the continuous angular-speed ratio (cUV / 2) / radiusUV^2 on the compact closedBall
  have hrad_pos : ∀ u ∈ closedBall x₀.val.1 r₀, 0 < radiusUV M hM u := fun u hu =>
    productRadius_positive M hM (show (u, north) ∈ productDomain from hcb_sub hu)
  have hratio_cont : ContinuousOn (fun u : E2 => (cUV M hM u / 2) / (radiusUV M hM u) ^ 2)
      (closedBall x₀.val.1 r₀) := by
    have hc : ContinuousOn (fun u : E2 => cUV M hM u / 2) (closedBall x₀.val.1 r₀) :=
      ((cUV_continuousOn M hM).mono hcb_sub).div_const 2
    have hr : ContinuousOn (fun u : E2 => (radiusUV M hM u) ^ 2) (closedBall x₀.val.1 r₀) :=
      ((radiusUV_continuousOn M hM).mono hcb_sub).pow 2
    refine hc.div hr fun u hu => ?_
    exact pow_ne_zero 2 (hrad_pos u hu).ne'
  obtain ⟨C₀, hC₀⟩ := hcb_comp.exists_bound_of_continuousOn hratio_cont
  let K : ℝ := Real.sqrt (max C₀ 0) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_bound : ∀ u ∈ closedBall x₀.val.1 r₀,
      cUV M hM u / 2 ≤ (K * radiusUV M hM u) ^ 2 := by
    intro u hu
    have hnorm : (cUV M hM u / 2) / (radiusUV M hM u) ^ 2 ≤ max C₀ 0 := by
      have hle := hC₀ u hu
      rw [Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans (hle.trans (le_max_left _ _))
    have hr2 : 0 < (radiusUV M hM u) ^ 2 := sq_pos_of_pos (hrad_pos u hu)
    have h1 : cUV M hM u / 2 ≤ max C₀ 0 * (radiusUV M hM u) ^ 2 :=
      (div_le_iff₀ hr2).mp hnorm
    have hK2 : max C₀ 0 ≤ K ^ 2 := by
      have hs : (Real.sqrt (max C₀ 0)) ^ 2 = max C₀ 0 := Real.sq_sqrt (le_max_right _ _)
      have hsq : 0 ≤ Real.sqrt (max C₀ 0) := Real.sqrt_nonneg _
      dsimp [K]
      nlinarith
    have h2 : max C₀ 0 * (radiusUV M hM u) ^ 2 ≤ K ^ 2 * (radiusUV M hM u) ^ 2 :=
      mul_le_mul_of_nonneg_right hK2 hr2.le
    have h3 : K ^ 2 * (radiusUV M hM u) ^ 2 = (K * radiusUV M hM u) ^ 2 := by ring
    linarith
  -- 3. Choose ε_E > 0 so ball x₀ ε_E ⊆ E, and pick δ > 0 small enough for both closedBall and E
  obtain ⟨εE, hεE, hballE⟩ := Metric.isOpen_iff.mp hE x₀ hxE
  let δ : ℝ := min (r₀ / 2) (min (εE / 4) (εE / (4 * K)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  -- Helper: any UV point within ±δ of x₀ lies in closedBall x₀.val.1 r₀
  have hbox_to_cb : ∀ u : E2, |u 0 - fullTargetU x₀| ≤ δ → |u 1 - fullTargetV x₀| ≤ δ →
      u ∈ closedBall x₀.val.1 r₀ := by
    intro u h0 h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnsq : ‖u - x₀.val.1‖ ^ 2 ≤ r₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0' : (u 0 - x₀.val.1 0) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 0 - x₀.val.1 0)]) h0
      have h1' : (u 1 - x₀.val.1 1) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 1 - x₀.val.1 1)]) h1
      have hδr : δ ≤ r₀ / 2 := min_le_left _ _
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg δ, sq_nonneg r₀]
    nlinarith [norm_nonneg (u - x₀.val.1)]
  -- 4. Verify all properties of U = minkCone x₀ K δ
  let U : Set FullTarget := minkCone x₀ K δ
  have hU_open : IsOpen U := minkCone_open x₀ K δ
  have hxU : x₀ ∈ U := mem_minkCone_self x₀ hK_pos hδ_pos
  have hU_conv : NativeOrderConvex M hM U :=
    minkCone_orderConvex M hM x₀ hK_pos.le fun z hzU hzV =>
      hK_bound z.val.1 (hbox_to_cb z.val.1 hzU hzV)
  have hU_front : nativeMeasure M hM (frontier U) = 0 :=
    minkCone_frontier_measure_zero M hM x₀ hK_pos
  -- Closure stays inside closedBall (x₀.val.1, r₀) × Sphere AND inside ball x₀ εE ⊆ E
  have hcl_sub_box : closure U ⊆ {y : FullTarget |
      |fullTargetU y - fullTargetU x₀| ≤ δ ∧ |fullTargetV y - fullTargetV x₀| ≤ δ ∧
      ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤ 2 * K * δ} := by
    have hU : Continuous fullTargetU := continuous_fullTargetU
    have hV : Continuous fullTargetV := continuous_fullTargetV
    have hS : Continuous (fun y : FullTarget => ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖) :=
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
        continuous_const).norm
    have hclosed : IsClosed {y : FullTarget |
        |fullTargetU y - fullTargetU x₀| ≤ δ ∧ |fullTargetV y - fullTargetV x₀| ≤ δ ∧
        ‖(y.val.2 : E3) - (x₀.val.2 : E3)‖ ≤ 2 * K * δ} :=
      (isClosed_le (hU.sub continuous_const).abs continuous_const).inter
        ((isClosed_le (hV.sub continuous_const).abs continuous_const).inter
          (isClosed_le hS continuous_const))
    refine closure_minimal (fun y hy => ⟨abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2.1]⟩,
      abs_le.mpr ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2.1]⟩, ?_⟩) hclosed
    linarith [hy.2.2.2.2.1, hy.2.2.2.2.2]
  have hcl_sub_E : closure U ⊆ E := by
    intro y hy
    obtain ⟨h0, h1, hS⟩ := hcl_sub_box hy
    apply hballE
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    apply max_lt
    · have hnsq : (dist y.val.1 x₀.val.1) ^ 2 < εE ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0' : (y.val.1 0 - x₀.val.1 0) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y.val.1 0 - x₀.val.1 0)]) h0
        have h1' : (y.val.1 1 - x₀.val.1 1) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y.val.1 1 - x₀.val.1 1)]) h1
        have hδε : δ ≤ εE / 4 := (min_le_right _ _).trans (min_le_left _ _)
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg δ, sq_nonneg εE]
      nlinarith [dist_nonneg (x := y.val.1) (y := x₀.val.1)]
    · rw [Subtype.dist_eq, dist_eq_norm]
      have hδK : δ ≤ εE / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
      have h2K : 2 * K * δ ≤ εE / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hδK (by positivity : (0 : ℝ) ≤ 2 * K)
        have hsimp : 2 * K * (εE / (4 * K)) = εE / 2 := by field_simp [hK_pos.ne']; ring
        linarith
      linarith
  have hcl_comp : IsCompact (closure U) := by
    let K_amb : Set ProductSpace := closedBall x₀.val.1 r₀ ×ˢ (univ : Set Sphere)
    have hK_amb_comp : IsCompact K_amb := hcb_comp.prod isCompact_univ
    let K_ft : Set FullTarget := (Subtype.val : FullTarget → ProductSpace) ⁻¹' K_amb
    have hK_ft_comp : IsCompact K_ft := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : FullTarget → ProductSpace) '' K_ft = K_amb := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz; exact ⟨⟨z, hcb_sub hz.1⟩, hz, rfl⟩
      convert hK_amb_comp using 1
    have hsub_K : closure U ⊆ K_ft := by
      intro y hy
      obtain ⟨h0, h1, _⟩ := hcl_sub_box hy
      exact ⟨hbox_to_cb y.val.1 h0 h1, mem_univ _⟩
    exact hK_ft_comp.of_isClosed_subset isClosed_closure hsub_K
  exact ⟨U, hU_open, hxU, hcl_sub_E, hcl_comp, hU_conv, hU_front,
    fun S T hSm hTm hST hSf hTf =>
      schwarzschild_capacity_tendsto M hM U hU_open.measurableSet hcl_comp hU_conv hU_front
        S T hSm hTm hST hSf hTf⟩

/-- Local cofinal named-patch window theorem (`prop:stationary` (iv)):
for every named Schwarzschild stationary patch `region δ p` (`U_ext`, `U_infall δ`, `U_rad`),
every point `x₀ ∈ region δ p`, and every open neighborhood `E` of `x₀`, there exists an open,
precompact, causally order-convex, null-frontier window `U` with `x₀ ∈ U` and
`closure U ⊆ E ∩ region δ p` on which the finite whole-path min-cut capacity converges to
the continuum causal-kernel infimum for every disjoint measurable null-frontier query `(S, T)`. -/
theorem exists_local_named_patch_window (M : ℝ) (hM : 0 < M)
    (δ : ℝ) (p : PatchName) (x₀ : FullTarget) (hxP : x₀ ∈ region δ p)
    {E : Set FullTarget} (hE : IsOpen E) (hxE : x₀ ∈ E) :
    ∃ U : Set FullTarget,
      IsOpen U ∧ x₀ ∈ U ∧ closure U ⊆ E ∩ region δ p ∧ IsCompact (closure U) ∧
      NativeOrderConvex M hM U ∧ nativeMeasure M hM (frontier U) = 0 ∧
      ∀ (S T : Set FullTarget) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
        (hST : Disjoint S T)
        (_hSf : nativeMeasure M hM (frontier S) = 0)
        (_hTf : nativeMeasure M hM (frontier T) = 0),
        Tendsto (fun n => finiteMinimum M hM n U S T hST) atTop
          (𝓝 (continuumMinimum (nativeMeasure M hM) (continuumCausalKernel M hM U)
            (continuumBoundary S T hSm hTm hST))) :=
  exists_local_admissible_window M hM x₀ (hE.inter (region_open δ p)) ⟨hxE, hxP⟩

end LocalCofinalWindows

#print axioms stereoLine_nativeCausal
#print axioms stereo_open_ball_causal
#print axioms nativeCausal_frontier_measure_zero
#print axioms native_diagonal_measure_zero
#print axioms continuumCausalKernel_integrable
#print axioms schwarzschild_L1_kernel_tendsto
#print axioms schwarzschild_selectors_ae_eventually
#print axioms schwarzschild_capacity_tendsto
#print axioms targetStage_orderConvex
#print axioms targetStage_frontier_measure_zero
#print axioms region_frontier_measure_zero
#print axioms schwarzschild_cofinal_window_capacity_tendsto
#print axioms schwarzschild_named_patch_window_capacity_tendsto
#print axioms exists_local_admissible_window
#print axioms exists_local_named_patch_window

end SixBirdsBH.Singularity.C2.SchwarzschildCapacityLimit
